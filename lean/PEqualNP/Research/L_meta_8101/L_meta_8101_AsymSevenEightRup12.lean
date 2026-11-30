import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup11

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d7943 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b476 : v 476 := u11x1 (d7797 v h) (neg2 b8) (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b44 : ¬ v 44 := u5x1 (d7908 v h) (neg2 b8) (neg2 b28) (neg2 b62) (neg2 b171)
  have b172 : ¬ v 172 := u13x0 (d6351 v h) b221 b211 b289 b337 b443 b20 (neg2 b62) b19 (neg2 b18) b7 b27 (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b28)
  have b35 : v 35 := u14x7 (d6920 v h) b21 (neg2 b378) b172 (neg2 b62) b61 b19 (neg2 b18) b7 b20 (neg2 b10) b27 (neg2 b8) (neg2 b2)
  have b52 : v 52 := u7x1 (d7796 v h) b44 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b53 : ¬ v 53 := u4x3 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  exact u2x2 h.g23.c2110 (neg2 b397) (neg2 b299)

theorem d7944 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 397 ∨ v 514 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b522 : v 522 := u5x4 h.g30.c2608 b35 b519 b520 b521
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d7945 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 10 ∨ ¬ v 476 ∨ v 438 ∨ ¬ v 31 ∨ v 514 ∨ v 436 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b63 : v 63 := u10x0 (d7944 v h) (neg2 b397) b514 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b79)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b47 : ¬ v 47 := u4x3 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  exact u5x5 h.g25.c2263 b14 b435 b436 b437 b438

theorem d7946 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 9 ∨ v 27 ∨ v 560 ∨ v 552 ∨ ¬ v 476 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b397 : ¬ v 397 := u14x0 (d7945 v h) (neg2 b10) (neg2 b476) b438 (neg2 b31) b514 b436 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b79)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b29 : ¬ v 29 := u4x1 h.g5.c495 (neg2 b28) (neg2 b52) (neg2 b53)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b553 : ¬ v 553 := u3x0 h.g32.c2814 (neg2 b299) b29
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  have b335 : v 335 := u2x1 h.g27.c2364 (neg2 b462)
  have b554 : ¬ v 554 := u3x0 h.g32.c2820 (neg2 b335) b27
  have b562 : ¬ v 562 := u5x0 (d7741 v h) (neg2 b323) (neg2 b6) (neg2 b335) (neg2 b3)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b302 : ¬ v 302 := u2x0 h.g17.c1492 b89
  have b304 : ¬ v 304 := u3x0 h.g17.c1510 (neg2 b101) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  exact u6x6 h.g17.c1468 (neg2 b299) b300 b301 b302 b303 b304

theorem d7947 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 34 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 52 ∨ ¬ v 28 ∨ v 514 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 515 := by
  apply Classical.byContradiction
  intro rejected
  have b398 : v 398 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b515 : ¬ v 515 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b29 : ¬ v 29 := u4x1 h.g5.c495 (neg2 b28) (neg2 b52) (neg2 b53)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d7948 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 7 ∨ v 564 ∨ ¬ v 476 ∨ ¬ v 52 ∨ ¬ v 28 ∨ v 49 ∨ v 325 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 392 ∨ v 324 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b63 : v 63 := u10x0 (d7944 v h) (neg2 b397) b514 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b79)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b53 : ¬ v 53 := u4x3 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b52)
  have b44 : ¬ v 44 := u4x2 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b45)
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b323 : ¬ v 323 := u9x1 (d7891 v h) (neg2 b275) b592 b620 b564 b49 b325 b324 (neg2 b79)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  exact u2x2 h.g23.c2101 (neg2 b394) b323

theorem d7949 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 52 ∨ ¬ v 31 ∨ ¬ v 28 ∨ v 428 ∨ v 404 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b53 : ¬ v 53 := u4x3 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b52)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45) (neg2 b47)

theorem d7950 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ v 63 ∨ v 514 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b429 : v 429 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b299 : ¬ v 299 := u2x1 h.g25.c2236 (neg2 b429)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b522 : v 522 := u5x4 h.g30.c2608 b35 b519 b520 b521
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d7951 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 27 ∨ v 560 ∨ v 552 ∨ ¬ v 476 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b29 : ¬ v 29 := u9x0 (d7949 v h) b10 (neg2 b9) (neg2 b52) (neg2 b31) (neg2 b28) b428 b404 (neg2 b79)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b429 : ¬ v 429 := u10x0 (d7950 v h) b63 b514 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b79)
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b553 : ¬ v 553 := u3x0 h.g32.c2814 (neg2 b299) b29
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  have b335 : v 335 := u2x1 h.g27.c2364 (neg2 b462)
  have b554 : ¬ v 554 := u3x0 h.g32.c2820 (neg2 b335) b27
  have b562 : ¬ v 562 := u5x0 (d7938 v h) (neg2 b329) (neg2 b335) (neg2 b2) (neg2 b5)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b302 : ¬ v 302 := u2x0 h.g17.c1492 b89
  have b304 : ¬ v 304 := u3x0 h.g17.c1510 (neg2 b101) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  exact u6x6 h.g17.c1468 (neg2 b299) b300 b301 b302 b303 b304

theorem d7952 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 10 ∨ v 9 ∨ v 27 ∨ v 564 ∨ ¬ v 476 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 28 ∨ v 49 ∨ v 325 ∨ ¬ v 3 ∨ v 396 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b172 : ¬ v 172 := u13x0 (d6351 v h) b221 b211 b289 b337 b443 b20 (neg2 b62) b19 (neg2 b18) b7 b27 (neg2 b2)
  have b397 : ¬ v 397 := u17x0 (d7948 v h) b7 b564 (neg2 b476) (neg2 b52) (neg2 b28) b49 b325 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) b392 b324 (neg2 b79)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b35 : v 35 := u16x2 (d6245 v h) b443 b172 b20 (neg2 b17) (neg2 b62) b444 (neg2 b6) (neg2 b18) b7 b10 b27 b9 (neg2 b5) (neg2 b3) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  exact u10x10 (d7947 v h) (neg2 b398) b34 b33 (neg2 b476) (neg2 b52) (neg2 b28) b514 (neg2 b18) (neg2 b17) b515

theorem d7953 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 560 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b44 : ¬ v 44 := u7x1 (d7831 v h) (neg2 b31) (neg2 b7) (neg2 b52) (neg2 b28) b404 b403
  have b13 : ¬ v 13 := u4x1 h.g0.c77 (neg2 b7) (neg2 b28) (neg2 b31)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b562 : ¬ v 562 := u5x0 (d7938 v h) (neg2 b329) (neg2 b335) (neg2 b2) (neg2 b5)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d7954 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 10 ∨ v 7 ∨ v 564 ∨ ¬ v 476 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 31 ∨ ¬ v 28 ∨ v 49 ∨ v 325 ∨ v 436 ∨ ¬ v 3 ∨ v 404 ∨ v 396 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b397 : ¬ v 397 := u17x0 (d7948 v h) b7 b564 (neg2 b476) (neg2 b52) (neg2 b28) b49 b325 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) b392 b324 (neg2 b79)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b27 : v 27 := u21x3 (d7952 v h) b7 b10 b9 b564 (neg2 b476) b20 (neg2 b52) (neg2 b28) b49 b325 (neg2 b3) b396 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b29 : ¬ v 29 := u4x1 h.g5.c495 (neg2 b28) (neg2 b52) (neg2 b53)
  have b281 : v 281 := u2x1 h.g25.c2257 (neg2 b437)
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d7955 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 476 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b7 : ¬ v 7 := u7x0 (d7953 v h) b560 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b9 : v 9 := u23x0 (d7954 v h) b10 b7 b564 (neg2 b476) b20 (neg2 b52) (neg2 b31) (neg2 b28) b49 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b27 : v 27 := u9x1 (d7951 v h) (neg2 b9) b560 b552 (neg2 b476) (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b29 : ¬ v 29 := u9x0 (d7949 v h) b10 (neg2 b9) (neg2 b52) (neg2 b31) (neg2 b28) b428 b404 (neg2 b79)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b51 : ¬ v 51 := u4x2 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b52)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b43 : ¬ v 43 := u4x2 h.g5.c465 (neg2 b27) (neg2 b31) (neg2 b47)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  have b35 : v 35 := u5x0 h.g30.c2608 b519 b520 b521 b522
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d7956 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b7 : ¬ v 7 := u7x0 (d7953 v h) b560 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b397 : ¬ v 397 := u17x0 (d7948 v h) b7 b564 (neg2 b476) (neg2 b52) (neg2 b28) b49 b325 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) b392 b324 (neg2 b79)
  have b10 : v 10 := u7x0 (d7955 v h) (neg2 b476) b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b27 : v 27 := u10x2 (d7946 v h) (neg2 b10) b9 b560 b552 (neg2 b476) (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b281 : v 281 := u2x1 h.g25.c2257 (neg2 b437)
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d7959 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 55 ∨ v 436 ∨ v 404 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7960 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b47 : v 47 := u7x0 (d7959 v h) b55 b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b44 : ¬ v 44 := u4x2 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b47)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b470 : ¬ v 470 := u2x0 h.g27.c2388 b55
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b27 : ¬ v 27 := u4x2 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b31)
  have b41 : ¬ v 41 := u4x2 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b47)
  have b469 : v 469 := u5x3 h.g27.c2389 b23 b467 b468 b470
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b287 : v 287 := u2x1 h.g27.c2383 (neg2 b469)
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b477 : ¬ v 477 := u3x0 h.g28.c2437 (neg2 b287) b27
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b20 : v 20 := u6x1 (d7956 v h) (neg2 b476) (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b562 : ¬ v 562 := u6x0 (d7903 v h) (neg2 b323) b457 b425 (neg2 b62) (neg2 b171)
  have b590 : ¬ v 590 := u3x0 h.g36.c3198 (neg2 b323) b41
  have b618 : ¬ v 618 := u3x0 h.g39.c3495 (neg2 b323) b41
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d7961 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ ¬ v 323 ∨ ¬ v 329 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b590 : v 590 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u3x2 h.g36.c3199 (neg2 b590) (neg2 b329)
  have b41 : v 41 := u3x2 h.g36.c3198 (neg2 b590) (neg2 b323)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d7962 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 275 ∨ ¬ v 329 ∨ v 616 ∨ v 560 ∨ v 588 ∨ v 457 ∨ v 425 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b562 : ¬ v 562 := u6x0 (d7903 v h) (neg2 b323) b457 b425 (neg2 b62) (neg2 b171)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b590 : ¬ v 590 := u5x0 (d7961 v h) (neg2 b323) (neg2 b329) (neg2 b18) (neg2 b17)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : v 280 := u6x5 h.g14.c1288 (neg2 b275) b276 b277 b278 b279
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  have b42 : v 42 := u3x2 h.g39.c3496 (neg2 b618) (neg2 b329)
  have b41 : v 41 := u3x2 h.g39.c3495 (neg2 b618) (neg2 b323)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d7963 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b47 : v 47 := u7x0 (d7959 v h) b55 b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b44 : ¬ v 44 := u4x2 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b47)
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  exact u7x7 (d7953 v h) (neg2 b7) b560 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)

theorem d7964 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b47 : v 47 := u7x0 (d7959 v h) b55 b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b44 : ¬ v 44 := u4x2 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b47)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b14 : ¬ v 14 := u5x0 (d7960 v h) (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b281 : v 281 := u2x1 h.g25.c2257 (neg2 b437)
  have b7 : ¬ v 7 := u5x0 (d7963 v h) (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b562 : ¬ v 562 := u6x0 (d7903 v h) (neg2 b323) b457 b425 (neg2 b62) (neg2 b171)
  have b590 : ¬ v 590 := u5x0 (d7961 v h) (neg2 b323) (neg2 b329) (neg2 b18) (neg2 b17)
  have b275 : ¬ v 275 := u10x1 (d7962 v h) (neg2 b323) (neg2 b329) b616 b560 b588 b457 b425 (neg2 b62) (neg2 b171)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b618 : ¬ v 618 := u3x0 h.g39.c3496 (neg2 b329) b42
  exact u4x4 (d4246 v h) (neg2 b103) b618 b615 b616

theorem d7965 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 437 ∨ v 405 ∨ v 592 ∨ v 620 ∨ v 564 ∨ v 49 ∨ v 331 ∨ v 325 ∨ v 436 ∨ v 404 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 330 ∨ v 324 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inl z))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b323 : ¬ v 323 := u9x1 (d7891 v h) (neg2 b275) b592 b620 b564 b49 b325 b324 (neg2 b79)
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  exact u5x5 h.g25.c2263 b14 b435 b436 b437 b438

theorem d7966 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b31 : v 31 := u4x0 (d7942 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b8 : ¬ v 8 := u4x0 (d7943 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : ¬ v 52 := u4x0 (d7964 v h) (neg2 b28) (neg2 b62) (neg2 b171)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b32 : ¬ v 32 := u6x2 (d7753 v h) (neg2 b31) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b55 : v 55 := u7x1 (d7959 v h) b47 b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b275 : ¬ v 275 := u16x0 (d7965 v h) b437 b405 b592 b620 b564 b49 b331 b325 b436 b404 (neg2 b5) (neg2 b6) b330 b324 (neg2 b79)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b445 : ¬ v 445 := u4x3 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b375)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x2 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b28)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b478 : ¬ v 478 := u3x0 h.g28.c2445 (neg2 b335) b27
  have b554 : ¬ v 554 := u3x0 h.g32.c2820 (neg2 b335) b27
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b476 : v 476 := u12x0 (d7886 v h) b426 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b87 : v 87 := u12x1 (d7864 v h) b101 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b552 : v 552 := u5x2 h.g32.c2784 (neg2 b87) b551 b553 b554
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b54 : ¬ v 54 := u14x3 (d7877 v h) (neg2 b31) (neg2 b28) (neg2 b64) (neg2 b55) b478 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  exact u4x4 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44) (neg2 b46)

theorem d7967 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ ¬ v 287 ∨ ¬ v 281 ∨ ¬ v 2 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g32.c2811 (neg2 b553) (neg2 b281)
  have b27 : v 27 := u3x2 h.g32.c2812 (neg2 b553) (neg2 b287)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7968 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 405 ∨ ¬ v 7 ∨ ¬ v 44 ∨ v 592 ∨ v 620 ∨ v 564 ∨ v 49 ∨ v 331 ∨ v 325 ∨ v 436 ∨ v 404 ∨ ¬ v 5 ∨ v 373 ∨ ¬ v 6 ∨ v 330 ∨ v 324 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  have b437 : v 437 := u16x1 (d7965 v h) (neg2 b275) b405 b592 b620 b564 b49 b331 b325 b436 b404 (neg2 b5) (neg2 b6) b330 b324 (neg2 b79)
  exact u2x2 h.g25.c2259 (neg2 b437) b47

theorem d7969 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 323 ∨ v 553 ∨ ¬ v 281 ∨ v 608 ∨ v 552 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  exact u12x12 (d7864 v h) b101 b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221

theorem d7970 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 7 ∨ v 52 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b553 : ¬ v 553 := u5x0 (d7967 v h) (neg2 b287) (neg2 b281) (neg2 b2) (neg2 b5)
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b275 : ¬ v 275 := u9x0 (d7891 v h) (neg2 b323) b592 b620 b564 b49 b325 b324 (neg2 b79)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b27 : ¬ v 27 := u16x0 (d7969 v h) (neg2 b323) b553 (neg2 b281) b608 b552 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b445 : ¬ v 445 := u4x3 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b375)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b609 : ¬ v 609 := u3x0 h.g38.c3406 (neg2 b287) b27
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b554 : ¬ v 554 := u5x0 (d7932 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  exact u12x12 (d7864 v h) b101 b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221

theorem d7971 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 52 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b553 : ¬ v 553 := u5x0 (d7967 v h) (neg2 b287) (neg2 b281) (neg2 b2) (neg2 b5)
  have b323 : ¬ v 323 := u5x0 (d7970 v h) (neg2 b7) b52 (neg2 b62) (neg2 b171)
  have b405 : v 405 := u18x1 (d7968 v h) b323 (neg2 b7) (neg2 b44) b592 b620 b564 b49 b331 b325 b436 b404 (neg2 b5) b373 (neg2 b6) b330 b324 (neg2 b79)
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  exact u15x15 (d7911 v h) b94 b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210

theorem d7972 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b7 : ¬ v 7 := u4x0 (d7971 v h) b52 (neg2 b62) (neg2 b171)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b553 : ¬ v 553 := u5x0 (d7967 v h) (neg2 b287) (neg2 b281) (neg2 b2) (neg2 b5)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b8 : v 8 := u15x3 (d7911 v h) b94 b87 b221 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b20 : v 20 := u11x5 (d6346 v h) b87 b221 b211 b213 b223 b220 b210 (neg2 b18) b7 (neg2 b2)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d7975 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ v 7 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b8 : v 8 := u15x3 (d7911 v h) b94 b87 b221 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b20 : v 20 := u11x5 (d6346 v h) b87 b221 b211 b213 b223 b220 b210 (neg2 b18) b7 (neg2 b2)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d7976 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 582 ∨ ¬ v 101 ∨ v 212 ∨ ¬ v 281 ∨ v 7 ∨ v 608 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ v 210 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b27 : v 27 := u3x2 h.g35.c3117 (neg2 b582) (neg2 b335)
  have b23 : v 23 := u3x2 h.g26.c2322 (neg2 b446) (neg2 b359)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u3x2 h.g26.c2323 (neg2 b446) (neg2 b365)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d7978 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ v 213 ∨ ¬ v 26 ∨ ¬ v 553 ∨ v 7 ∨ ¬ v 2 ∨ v 211 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b30 : v 30 := u3x2 h.g38.c3409 (neg2 b609) (neg2 b305)
  have b32 : v 32 := u3x2 h.g32.c2816 (neg2 b553) (neg2 b317)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d7980 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 223 ∨ v 218 ∨ v 213 ∨ v 7 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 136 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d7981 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 54 ∨ ¬ v 101 ∨ ¬ v 553 ∨ ¬ v 414 ∨ v 441 ∨ v 608 ∨ v 440 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b365 : ¬ v 365 := u3x1 h.g25.c2197 (neg2 b414) b16
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b56 : v 56 := u2x1 h.g26.c2273 (neg2 b442)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b30 : v 30 := u3x2 h.g38.c3409 (neg2 b609) (neg2 b305)
  have b32 : v 32 := u3x2 h.g32.c2816 (neg2 b553) (neg2 b317)
  exact u4x4 h.g6.c503 (neg2 b30) (neg2 b32) (neg2 b54) (neg2 b56)

theorem d7982 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 101 ∨ ¬ v 553 ∨ ¬ v 446 ∨ ¬ v 414 ∨ v 441 ∨ v 608 ∨ v 440 ∨ ¬ v 3 ∨ v 408 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b16 : v 16 := u9x0 (d7981 v h) (neg2 b54) (neg2 b101) (neg2 b553) (neg2 b414) b441 b608 b440 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b365 : ¬ v 365 := u3x1 h.g26.c2323 (neg2 b446) b24
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b30 : v 30 := u3x2 h.g38.c3409 (neg2 b609) (neg2 b305)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b32 : v 32 := u3x2 h.g32.c2816 (neg2 b553) (neg2 b317)
  have b410 : v 410 := u5x4 h.g24.c2148 b15 b407 b408 b409
  have b56 : ¬ v 56 := u4x3 h.g6.c503 (neg2 b30) (neg2 b32) (neg2 b54)
  exact u2x2 h.g24.c2147 (neg2 b410) b56

theorem d7984 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 553 ∨ ¬ v 101 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b359 : ¬ v 359 := u4x1 (d7781 v h) b281 (neg2 b62) (neg2 b171)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b11 : ¬ v 11 := u13x0 (d7755 v h) (neg2 b7) b94 (neg2 b3) b216 (neg2 b2) (neg2 b5) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b221
  have b54 : ¬ v 54 := u14x0 (d7982 v h) (neg2 b101) (neg2 b553) (neg2 b446) (neg2 b414) b441 b608 b440 (neg2 b3) b408 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b79)
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  exact u2x2 h.g24.c2125 (neg2 b402) b54

theorem d7988 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 94 ∨ v 20 ∨ v 8 ∨ ¬ v 3 ∨ v 216 ∨ v 220 ∨ v 215 ∨ ¬ v 17 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b217 : v 217 := u6x3 h.g12.c1084 b8 b215 b216 b218 b219
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d7989 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 7 ∨ v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b11 : ¬ v 11 := u13x0 (d7755 v h) (neg2 b7) b94 (neg2 b3) b216 (neg2 b2) (neg2 b5) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b221
  have b87 : v 87 := u15x1 (d7911 v h) b94 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  have b445 : ¬ v 445 := u4x3 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b375)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b101 : v 101 := u10x0 (d7988 v h) b94 b20 b8 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b281 : v 281 := u6x0 (d7984 v h) (neg2 b553) (neg2 b101) (neg2 b7) (neg2 b62) (neg2 b171)
  have b441 : v 441 := u14x5 (d7982 v h) (neg2 b54) (neg2 b101) (neg2 b553) (neg2 b446) (neg2 b414) b608 b440 (neg2 b3) b408 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b79)
  have b26 : v 26 := u3x2 h.g32.c2811 (neg2 b553) (neg2 b281)
  have b317 : ¬ v 317 := u2x1 h.g25.c2269 (neg2 b441)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d7992 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 582 ∨ v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b281 : v 281 := u4x0 (d7781 v h) (neg2 b359) (neg2 b62) (neg2 b171)
  have b470 : ¬ v 470 := u2x0 h.g27.c2387 (neg2 b359)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b31 : v 31 := u6x3 (d7914 v h) (neg2 b582) (neg2 b87) b552 (neg2 b62) (neg2 b171)
  have b26 : v 26 := u3x2 h.g32.c2811 (neg2 b553) (neg2 b281)
  have b287 : ¬ v 287 := u5x1 (d7967 v h) (neg2 b553) (neg2 b281) (neg2 b2) (neg2 b5)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b469 : ¬ v 469 := u2x0 h.g27.c2383 b287
  exact u5x5 h.g27.c2389 b23 b467 b468 b469 b470

theorem d7994 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 553 ∨ ¬ v 101 ∨ v 213 ∨ v 7 ∨ v 608 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 210 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b26 : v 26 := u3x2 h.g32.c2811 (neg2 b553) (neg2 b281)
  have b287 : ¬ v 287 := u5x1 (d7967 v h) (neg2 b553) (neg2 b281) (neg2 b2) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b609 : ¬ v 609 := u8x0 (d7978 v h) b213 (neg2 b26) (neg2 b553) b7 (neg2 b2) b211 b210
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d7996 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 101 ∨ v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b359 : ¬ v 359 := u4x1 (d7781 v h) b281 (neg2 b62) (neg2 b171)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b7 : ¬ v 7 := u5x1 (d7989 v h) b94 b554 (neg2 b62) (neg2 b171)
  have b87 : v 87 := u15x1 (d7975 v h) b94 b7 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b54 : ¬ v 54 := u14x0 (d7982 v h) (neg2 b101) (neg2 b553) (neg2 b446) (neg2 b414) b441 b608 b440 (neg2 b3) b408 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b79)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b465 : ¬ v 465 := u2x0 h.g27.c2373 (neg2 b305)
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7997 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 101 ∨ v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b281 : v 281 := u5x0 (d7996 v h) (neg2 b101) b554 (neg2 b62) (neg2 b171)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b582 : ¬ v 582 := u5x1 (d7992 v h) (neg2 b87) b554 (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b7 : ¬ v 7 := u5x1 (d7989 v h) b94 b554 (neg2 b62) (neg2 b171)
  exact u11x11 (d7994 v h) (neg2 b281) (neg2 b553) (neg2 b101) b213 b7 b608 (neg2 b2) (neg2 b5) b211 b210 (neg2 b79)

theorem d8002 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b87 : v 87 := u12x1 (d7864 v h) b101 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b582 : ¬ v 582 := u5x1 (d7992 v h) (neg2 b87) b554 (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b7 : ¬ v 7 := u5x1 (d7989 v h) b94 b554 (neg2 b62) (neg2 b171)
  exact u14x14 (d7980 v h) b101 b223 b218 b213 b7 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221

theorem d8003 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 413 ∨ ¬ v 582 ∨ ¬ v 101 ∨ v 608 ∨ v 440 ∨ v 404 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b317 : ¬ v 317 := u3x1 h.g24.c2189 (neg2 b413) b16
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b441 : v 441 := u5x3 h.g26.c2274 b16 b439 b440 b442
  have b13 : ¬ v 13 := u4x0 h.g1.c84 (neg2 b15) (neg2 b31) (neg2 b32)
  have b48 : v 48 := u2x1 h.g25.c2270 (neg2 b441)
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b47 : ¬ v 47 := u4x2 h.g5.c476 (neg2 b31) (neg2 b32) (neg2 b48)
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d8004 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b101 : v 101 := u4x0 (d8002 v h) b554 (neg2 b62) (neg2 b171)
  have b87 : ¬ v 87 := u5x0 (d7997 v h) (neg2 b101) b554 (neg2 b62) (neg2 b171)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b281 : v 281 := u5x0 (d7996 v h) (neg2 b101) b554 (neg2 b62) (neg2 b171)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b94 : v 94 := u15x0 (d7975 v h) b87 b7 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b446 : ¬ v 446 := u13x0 (d7976 v h) (neg2 b582) (neg2 b101) b212 (neg2 b281) b7 b608 (neg2 b2) (neg2 b5) b211 (neg2 b18) b210 b607
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b414 : ¬ v 414 := u4x2 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b445)
  have b375 : ¬ v 375 := u4x2 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b445)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b15 : ¬ v 15 := u10x0 (d8003 v h) (neg2 b413) (neg2 b582) (neg2 b101) b608 b440 b404 (neg2 b5) (neg2 b6) (neg2 b79)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b317 : ¬ v 317 := u3x1 h.g23.c2063 (neg2 b374) b15
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b409 : v 409 := u5x3 h.g24.c2148 b15 b407 b408 b410
  have b48 : ¬ v 48 := u4x3 h.g5.c476 (neg2 b31) (neg2 b32) (neg2 b47)
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d8005 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 7 ∨ ¬ v 52 ∨ v 436 ∨ v 404 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  exact u7x7 (d7959 v h) b47 b55 b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)

theorem d8006 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ ¬ v 47 ∨ ¬ v 582 ∨ v 440 ∨ v 408 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b48 : ¬ v 48 := u4x3 h.g5.c476 (neg2 b31) (neg2 b32) (neg2 b47)
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d8007 (v : Nat → Prop) (h : Inputs v) : v 554 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : ¬ v 554 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b52 : v 52 := u3x0 (d7972 v h) (neg2 b62) (neg2 b171)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b101 : v 101 := u4x0 (d8002 v h) b554 (neg2 b62) (neg2 b171)
  have b281 : v 281 := u5x0 (d7996 v h) (neg2 b101) b554 (neg2 b62) (neg2 b171)
  have b7 : v 7 := u4x0 (d8004 v h) b554 (neg2 b62) (neg2 b171)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b94 : v 94 := u5x0 (d7989 v h) (neg2 b7) b554 (neg2 b62) (neg2 b171)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b44 : v 44 := u6x0 (d7773 v h) b8 b20 (neg2 b582) (neg2 b62) (neg2 b171)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b13 : ¬ v 13 := u9x0 (d8005 v h) (neg2 b44) (neg2 b7) (neg2 b52) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b610 : ¬ v 610 := u8x0 (d8006 v h) (neg2 b47) (neg2 b582) b440 b408 (neg2 b5) (neg2 b6) (neg2 b382)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b25 : v 25 := u6x3 (d4432 v h) (neg2 b58) b375 b608 b610 (neg2 b101)
  have b26 : v 26 := u3x2 h.g38.c3405 (neg2 b609) (neg2 b281)
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d8008 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b554 : v 554 := u3x0 (d8007 v h) (neg2 b62) (neg2 b171)
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b466 : ¬ v 466 := u2x0 h.g27.c2376 (neg2 b353)
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d8009 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 46 ∨ ¬ v 554 ∨ v 436 ∨ v 404 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b31 : v 31 := u3x2 h.g32.c2823 (neg2 b554) (neg2 b359)
  have b47 : ¬ v 47 := u4x3 h.g5.c474 (neg2 b30) (neg2 b31) (neg2 b46)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d8019 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ ¬ v 46 ∨ ¬ v 554 ∨ v 440 ∨ v 408 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b30 : v 30 := u3x2 h.g38.c3417 (neg2 b610) (neg2 b353)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b32 : v 32 := u3x2 h.g32.c2824 (neg2 b554) (neg2 b365)
  have b48 : ¬ v 48 := u4x3 h.g5.c475 (neg2 b30) (neg2 b32) (neg2 b46)
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d8020 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 610 ∨ ¬ v 281 ∨ ¬ v 554 ∨ v 608 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b26 : v 26 := u3x2 h.g38.c3405 (neg2 b609) (neg2 b281)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b323 : ¬ v 323 := u3x1 h.g32.c2818 (neg2 b554) b25
  have b375 : v 375 := u6x1 (d4432 v h) (neg2 b58) b608 b25 b610 (neg2 b101)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d8021 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b28 : ¬ v 28 := u3x0 (d7966 v h) (neg2 b62) (neg2 b171)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b554 : v 554 := u3x0 (d8007 v h) (neg2 b62) (neg2 b171)
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b281 : v 281 := u4x0 (d7765 v h) (neg2 b353) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u3x0 (d8008 v h) (neg2 b62) (neg2 b171)
  have b582 : ¬ v 582 := u8x0 (d8009 v h) (neg2 b46) (neg2 b554) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b610 : ¬ v 610 := u8x0 (d8019 v h) (neg2 b46) (neg2 b554) b440 b408 (neg2 b5) (neg2 b6) (neg2 b382)
  have b101 : ¬ v 101 := u9x0 (d8020 v h) b610 (neg2 b281) (neg2 b554) b608 (neg2 b58) (neg2 b18) (neg2 b17) b607
  have b7 : v 7 := u14x4 (d7980 v h) b101 b223 b218 b213 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  exact u10x10 (d7988 v h) b101 b94 b20 b8 (neg2 b3) b216 b220 b215 (neg2 b17) b221

theorem d8022 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 136 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b25 : v 25 := u10x2 (d7721 v h) b62 b341 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b79)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  exact u7x7 (d5448 v h) (neg2 b78) b341 b62 b26 b27 (neg2 b5) (neg2 b2)

theorem d8024 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 28 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x2 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u11x11 (d6191 v h) b483 b26 b20 b487 b456 b455 b488 b484 b27 (neg2 b5) (neg2 b2)

theorem d8029 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 30 ∨ v 293 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  exact u7x7 (d5451 v h) (neg2 b78) b293 b62 b26 b27 (neg2 b5) (neg2 b2)

theorem d8032 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 67 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  exact u2x2 h.g11.c1003 b74 b80

theorem d8034 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 67 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  exact u2x2 h.g14.c1279 b76 b82

theorem d8035 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b42 : ¬ v 42 := u7x0 (d8034 v h) (neg2 b67) (neg2 b2) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  exact u2x2 h.g18.c1651 b77 b83

theorem d8036 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 2 ∨ v 135 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b67 : ¬ v 67 := u7x0 (d8035 v h) b26 (neg2 b2) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b341 : v 341 := u9x0 (d8022 v h) (neg2 b3) (neg2 b2) (neg2 b136) (neg2 b6) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  have b293 : ¬ v 293 := u5x2 (d7725 v h) (neg2 b341) (neg2 b2) b135 (neg2 b171)
  have b27 : v 27 := u7x4 (d5451 v h) (neg2 b78) b293 b62 b26 (neg2 b5) (neg2 b2)
  have b25 : v 25 := u8x6 (d7629 v h) b293 b484 b483 b480 (neg2 b18) b26 (neg2 b17)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d8037 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b26 : v 26 := u8x0 (d8036 v h) (neg2 b2) b135 (neg2 b6) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b67 : ¬ v 67 := u7x1 (d8032 v h) (neg2 b26) (neg2 b2) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b293 : ¬ v 293 := u9x7 (d7730 v h) b62 (neg2 b2) (neg2 b18) b25 (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b171)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b482 : v 482 := u5x4 h.g28.c2460 b25 b479 b480 b481
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d8038 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 67 ∨ ¬ v 171 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u7x0 (d8032 v h) (neg2 b67) (neg2 b2) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  exact u7x7 (d8035 v h) (neg2 b67) b26 (neg2 b2) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)

theorem d8039 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  exact u6x6 (d8038 v h) (neg2 b2) (neg2 b67) (neg2 b171) (neg2 b17) (neg2 b18) (neg2 b5)

theorem d8040 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u5x0 (d8039 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b171)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  exact u6x6 (d8037 v h) b135 (neg2 b6) (neg2 b17) (neg2 b18) (neg2 b58) (neg2 b171)

theorem d8041 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 25 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 67 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b415 : ¬ v 415 := u1x0 (d7625 v h) 
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b27 : v 27 := u7x4 (d5451 v h) (neg2 b78) b293 b62 b26 (neg2 b5) (neg2 b2)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b281 : v 281 := u8x0 (d4382 v h) b329 b420 b415 b419 (neg2 b25) b416 (neg2 b27)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b417 : v 417 := u5x3 h.g25.c2208 b3 b415 b416 b418
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b43 : ¬ v 43 := u4x3 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b41)
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b35 : v 35 := u5x0 h.g30.c2608 b519 b520 b521 b522
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b510 : ¬ v 510 := u3x0 h.g29.c2572 (neg2 b341) b36
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8042 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 2 ∨ v 135 ∨ v 17 ∨ v 209 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b415 : ¬ v 415 := u1x0 (d7625 v h) 
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b293 : v 293 := u9x0 (d8041 v h) (neg2 b25) b26 (neg2 b2) (neg2 b78) (neg2 b6) (neg2 b67) (neg2 b5) (neg2 b171)
  have b341 : ¬ v 341 := u5x0 (d7725 v h) (neg2 b2) (neg2 b293) b135 (neg2 b171)
  have b52 : v 52 := u7x1 (d7888 v h) (neg2 b293) (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b27 : v 27 := u7x4 (d5448 v h) (neg2 b78) b341 b62 b26 (neg2 b5) (neg2 b2)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b329 : v 329 := u8x1 (d4382 v h) b281 b420 b415 b419 (neg2 b25) b416 (neg2 b27)
  have b418 : v 418 := u5x4 h.g25.c2208 b3 b415 b416 b417
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8043 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 28 ∨ v 20 ∨ v 8 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 67 ∨ v 209 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b554 : ¬ v 554 := u5x0 (d7932 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8044 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ ¬ v 18 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u4x0 (d8040 v h) (neg2 b18) (neg2 b58) (neg2 b171)
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b26 : v 26 := u7x0 (d8042 v h) (neg2 b2) b135 b17 b209 (neg2 b5) (neg2 b171)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : v 7 := u8x6 (d6218 v h) b59 b17 b475 b448 b391 b476 b27
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b28 : ¬ v 28 := u6x1 (d8024 v h) (neg2 b7) (neg2 b2) (neg2 b18) (neg2 b5) (neg2 b171)
  have b293 : ¬ v 293 := u10x0 (d8043 v h) b28 b20 b8 b27 (neg2 b2) (neg2 b67) b209 (neg2 b5) (neg2 b171)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b33 : ¬ v 33 := u7x2 (d5072 v h) (neg2 b26) (neg2 b171) (neg2 b34) (neg2 b67) (neg2 b5) (neg2 b2)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  exact u4x4 (d6214 v h) (neg2 b171) b33 b35 b17

theorem d8045 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 6 ∨ ¬ v 135 ∨ v 17 ∨ ¬ v 18 ∨ v 209 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b7 : v 7 := u8x6 (d6218 v h) b59 b17 b475 b448 b391 b476 b27
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b28 : ¬ v 28 := u6x1 (d8024 v h) (neg2 b7) (neg2 b2) (neg2 b18) (neg2 b5) (neg2 b171)
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b293 : ¬ v 293 := u10x0 (d8043 v h) b28 b20 b8 b27 (neg2 b2) (neg2 b67) b209 (neg2 b5) (neg2 b171)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b9 : v 9 := u6x4 (d6842 v h) (neg2 b135) b34 b36 (neg2 b7) (neg2 b2)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u8x8 (d5615 v h) (neg2 b478) b20 b21 b444 b507 b443 b508 b29

theorem d8046 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 18 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u4x0 (d8040 v h) (neg2 b18) (neg2 b58) (neg2 b171)
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b135 : v 135 := u5x0 (d8044 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b3 : v 3 := u3x2 h.g7.c608 (neg2 b67) (neg2 b72)
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b26 : ¬ v 26 := u8x0 (d8045 v h) (neg2 b6) (neg2 b135) b17 (neg2 b18) b209 (neg2 b5) (neg2 b171)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b293 : ¬ v 293 := u9x7 (d7730 v h) b62 (neg2 b2) (neg2 b18) b25 (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b171)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b20 : v 20 := u3x2 h.g26.c2319 (neg2 b446) (neg2 b341)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b206 : ¬ v 206 := u3x0 h.g12.c1030 (neg2 b58) b7
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b76 : ¬ v 76 := u3x1 h.g8.c750 (neg2 b135) b42
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b43 : v 43 := u3x2 h.g10.c896 (neg2 b171) (neg2 b82)
  have b28 : ¬ v 28 := u4x1 h.g5.c462 (neg2 b27) (neg2 b43) (neg2 b44)
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8047 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 26 ∨ ¬ v 18 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u5x0 (d8044 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b6 : ¬ v 6 := u5x0 (d8046 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b17 : ¬ v 17 := u4x0 (d8040 v h) (neg2 b18) (neg2 b58) (neg2 b171)
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b206 : ¬ v 206 := u3x0 h.g12.c1030 (neg2 b58) b7
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b28 : ¬ v 28 := u4x1 h.g5.c462 (neg2 b27) (neg2 b43) (neg2 b44)
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8048 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 18 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u5x0 (d8046 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b17 : ¬ v 17 := u4x0 (d8040 v h) (neg2 b18) (neg2 b58) (neg2 b171)
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b135 : v 135 := u5x0 (d8044 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b478 : ¬ v 478 := u6x0 (d8047 v h) b26 (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b206 : ¬ v 206 := u3x0 h.g12.c1030 (neg2 b58) b7
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b28 : ¬ v 28 := u4x1 h.g5.c490 (neg2 b27) (neg2 b51) (neg2 b52)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8049 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b17 : ¬ v 17 := u4x0 (d8040 v h) (neg2 b18) (neg2 b58) (neg2 b171)
  have b67 : v 67 := u3x1 (d4719 v h) (neg2 b171) b17
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b135 : v 135 := u5x0 (d8044 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b26 : v 26 := u5x0 (d8048 v h) (neg2 b18) b209 (neg2 b58) (neg2 b171)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b7 : v 7 := u8x6 (d6218 v h) b59 b17 b475 b448 b391 b476 b27
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b9 : v 9 := u6x4 (d6842 v h) (neg2 b135) b34 b36 (neg2 b7) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u9x9 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21 b29

theorem d8050 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 135 ∨ v 209 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g8.c743 (neg2 b135)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b9 : v 9 := u6x4 (d6842 v h) (neg2 b135) b34 b36 (neg2 b7) (neg2 b2)
  have b299 : v 299 := u6x0 (d6841 v h) (neg2 b135) b34 b36 (neg2 b7) (neg2 b2)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b553 : ¬ v 553 := u3x0 h.g32.c2814 (neg2 b299) b29
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  exact u5x5 h.g32.c2784 (neg2 b87) b551 b552 b553 b554

theorem d8051 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 36 ∨ v 7 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b525 : v 525 := u5x3 h.g30.c2619 b36 b523 b524 b526
  have b299 : ¬ v 299 := u8x6 (d4233 v h) b37 b242 b614 b586 b241 b240 (neg2 b81)
  exact u2x2 h.g30.c2613 (neg2 b525) b299

theorem d8052 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 7 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b3 : v 3 := u3x2 h.g7.c608 (neg2 b67) (neg2 b72)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b6 : v 6 := u8x1 (d6494 v h) (neg2 b171) b62 b18 b7 b27 (neg2 b5) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b9 : ¬ v 9 := u7x0 (d8051 v h) b36 b7 (neg2 b26) b18 (neg2 b5) (neg2 b171)
  have b341 : ¬ v 341 := u7x0 (d6437 v h) b36 b524 b373 (neg2 b378) b7 b9
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  exact u3x3 h.g29.c2569 (neg2 b510) (neg2 b323) b33

theorem d8053 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 8 ∨ v 27 ∨ v 424 ∨ v 18 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  exact u3x3 h.g26.c2318 (neg2 b446) (neg2 b329) b18

theorem d8054 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d8049 v h) b209 (neg2 b58) (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b7 : ¬ v 7 := u6x0 (d8050 v h) (neg2 b26) (neg2 b135) b209 (neg2 b5) (neg2 b171)
  have b6 : v 6 := u8x1 (d6494 v h) (neg2 b171) b62 b18 b7 b27 (neg2 b5) (neg2 b2)
  have b36 : v 36 := u6x0 (d8052 v h) b7 (neg2 b26) b18 (neg2 b58) (neg2 b171)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b477 : ¬ v 477 := u6x0 (d8053 v h) b8 b27 b424 b18 (neg2 b79)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  exact u3x3 h.g26.c2310 (neg2 b445) (neg2 b281) b18

theorem d8055 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 478 ∨ ¬ v 36 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u4x0 (d8054 v h) b209 (neg2 b58) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b18 : ¬ v 18 := u4x0 (d8049 v h) b209 (neg2 b58) (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b27 : v 27 := u5x4 (d6087 v h) (neg2 b135) b444 b18 b26
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g8.c743 (neg2 b135)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b206 : ¬ v 206 := u3x0 h.g12.c1030 (neg2 b58) b7
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8056 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 36 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x0 (d8054 v h) b209 (neg2 b58) (neg2 b171)
  have b18 : ¬ v 18 := u4x0 (d8049 v h) b209 (neg2 b58) (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b454 : v 454 := u5x4 h.g26.c2345 b18 b451 b452 b453
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b35 : ¬ v 35 := u6x0 (d8055 v h) (neg2 b478) (neg2 b36) b209 (neg2 b58) (neg2 b171)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d8057 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 41 ∨ ¬ v 329 ∨ v 18 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b453 : v 453 := u5x3 h.g26.c2345 b18 b451 b452 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b34 : v 34 := u6x5 (d6787 v h) (neg2 b329) (neg2 b135) b61 b18 b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b33 : ¬ v 33 := u4x0 h.g6.c505 (neg2 b34) (neg2 b41) (neg2 b42)
  exact u3x3 h.g7.c611 (neg2 b67) (neg2 b75) b33

theorem d8058 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d8049 v h) b209 (neg2 b58) (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b26 : ¬ v 26 := u4x0 (d8054 v h) b209 (neg2 b58) (neg2 b171)
  have b27 : v 27 := u5x4 (d6087 v h) (neg2 b135) b444 b18 b26
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g8.c743 (neg2 b135)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d8056 v h) (neg2 b36) b209 (neg2 b58) (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b453 : v 453 := u5x3 h.g26.c2345 b18 b451 b452 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b35 : v 35 := u5x0 (d8057 v h) (neg2 b41) (neg2 b329) b18 (neg2 b171)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b206 : ¬ v 206 := u3x0 h.g12.c1030 (neg2 b58) b7
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8059 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 34 ∨ v 36 ∨ v 26 ∨ v 508 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  exact u3x3 h.g29.c2564 (neg2 b509) (neg2 b293) b36

theorem d8060 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 26 ∨ v 508 ∨ v 412 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b329 : ¬ v 329 := u6x0 (d8059 v h) b34 b36 b26 b508 (neg2 b171)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  exact u3x3 h.g29.c2572 (neg2 b510) (neg2 b341) b36

theorem d8061 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 67 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  exact u2x2 h.g18.c1651 b77 b83

theorem d8062 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b18 : ¬ v 18 := u4x0 (d8049 v h) b209 (neg2 b58) (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b26 : ¬ v 26 := u4x0 (d8054 v h) b209 (neg2 b58) (neg2 b171)
  have b36 : ¬ v 36 := u4x0 (d8058 v h) b209 (neg2 b58) (neg2 b171)
  have b34 : v 34 := u6x0 (d8060 v h) b36 b26 b508 b412 (neg2 b171)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b50 : ¬ v 50 := u6x0 (d8061 v h) (neg2 b34) (neg2 b2) (neg2 b67) (neg2 b5) (neg2 b171)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b453 : v 453 := u5x3 h.g26.c2345 b18 b451 b452 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b42)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  exact u2x2 h.g14.c1279 b76 b82

theorem d8064 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b135 : ¬ v 135 := u4x0 (d4999 v h) b67 b71 b70
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  exact u4x4 (d8040 v h) (neg2 b17) (neg2 b18) (neg2 b58) (neg2 b171)

theorem d8065 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 609 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b67 : v 67 := u3x0 (d8064 v h) (neg2 b58) (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b209 : v 209 := u3x0 (d8062 v h) (neg2 b58) (neg2 b171)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u5x0 (d6651 v h) (neg2 b244) (neg2 b209) b475 b476
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b281 : ¬ v 281 := u3x1 h.g38.c3405 (neg2 b609) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b28 : v 28 := u3x2 h.g38.c3407 (neg2 b609) (neg2 b293)
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b27 : ¬ v 27 := u4x0 h.g5.c434 (neg2 b28) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b18 : v 18 := u4x3 (d4983 v h) (neg2 b171) b27 b26
  have b17 : v 17 := u8x1 (d6218 v h) b59 b475 b448 b391 b476 b7 b27
  exact u4x4 (d8040 v h) (neg2 b17) (neg2 b18) (neg2 b58) (neg2 b171)

theorem d8066 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b67 : v 67 := u3x0 (d8064 v h) (neg2 b58) (neg2 b171)
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  exact u3x3 (d5671 v h) (neg2 b171) b136 b135

theorem d8067 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u3x0 (d8066 v h) (neg2 b58) (neg2 b171)
  have b67 : v 67 := u3x0 (d8064 v h) (neg2 b58) (neg2 b171)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b536 : ¬ v 536 := u2x0 h.g30.c2644 b63
  have b209 : v 209 := u3x0 (d8062 v h) (neg2 b58) (neg2 b171)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b535 : ¬ v 535 := u2x0 h.g30.c2643 (neg2 b382)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b537 : ¬ v 537 := u2x0 h.g30.c2647 (neg2 b317)
  have b26 : v 26 := u4x0 (d8065 v h) (neg2 b609) (neg2 b58) (neg2 b171)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b287 : ¬ v 287 := u3x1 h.g38.c3406 (neg2 b609) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b478 : ¬ v 478 := u3x0 h.g28.c2445 (neg2 b335) b27
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2476 (neg2 b489)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b28 : v 28 := u3x2 h.g38.c3407 (neg2 b609) (neg2 b293)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  have b374 : ¬ v 374 := u3x0 h.g23.c2063 (neg2 b317) b15
  have b538 : v 538 := u5x4 h.g30.c2652 b40 b535 b536 b537
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b347 : v 347 := u2x1 h.g30.c2649 (neg2 b538)
  exact u3x3 h.g23.c2068 (neg2 b375) (neg2 b347) b9

theorem d8068 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b209 : v 209 := u3x0 (d8062 v h) (neg2 b58) (neg2 b171)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b67 : v 67 := u3x0 (d8064 v h) (neg2 b58) (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b609 : ¬ v 609 := u3x0 (d8067 v h) (neg2 b58) (neg2 b171)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u5x0 (d6651 v h) (neg2 b244) (neg2 b209) b475 b476
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b477 : ¬ v 477 := u3x0 h.g28.c2437 (neg2 b287) b27
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2479 (neg2 b490)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b32 : v 32 := u3x2 h.g28.c2449 (neg2 b478) (neg2 b365)
  have b28 : v 28 := u3x2 h.g38.c3415 (neg2 b610) (neg2 b341)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  exact u3x3 h.g29.c2575 (neg2 b510) (neg2 b365) b40

theorem d8069 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b209 : v 209 := u3x0 (d8062 v h) (neg2 b58) (neg2 b171)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b508 : ¬ v 508 := u5x0 (d6651 v h) (neg2 b244) (neg2 b209) b475 b476
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b67 : v 67 := u3x0 (d8064 v h) (neg2 b58) (neg2 b171)
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b2 : v 2 := u3x0 (d8066 v h) (neg2 b58) (neg2 b171)
  have b609 : ¬ v 609 := u3x0 (d8067 v h) (neg2 b58) (neg2 b171)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b27 : v 27 := u3x0 (d8068 v h) (neg2 b58) (neg2 b171)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b329 : ¬ v 329 := u3x1 h.g38.c3413 (neg2 b610) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b32 : v 32 := u3x2 h.g28.c2449 (neg2 b478) (neg2 b365)
  have b28 : v 28 := u3x2 h.g38.c3415 (neg2 b610) (neg2 b341)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  exact u3x3 h.g29.c2575 (neg2 b510) (neg2 b365) b40

theorem d8071 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 40 ∨ ¬ v 2 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b536 : ¬ v 536 := u2x0 h.g30.c2644 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b535 : ¬ v 535 := u2x0 h.g30.c2643 (neg2 b382)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b34 : ¬ v 34 := u6x1 (d8061 v h) (neg2 b50) (neg2 b2) (neg2 b67) (neg2 b5) (neg2 b171)
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b347 : v 347 := u2x1 h.g30.c2594 (neg2 b518)
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b29 : v 29 := u3x2 h.g28.c2446 (neg2 b478) (neg2 b347)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b538 : v 538 := u5x4 h.g30.c2652 b40 b535 b536 b537
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b56 : v 56 := u2x1 h.g30.c2651 (neg2 b538)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b49) (neg2 b56)
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b441 : v 441 := u5x3 h.g26.c2274 b16 b439 b440 b442
  have b48 : ¬ v 48 := u4x1 h.g6.c567 (neg2 b41) (neg2 b49) (neg2 b56)
  exact u2x2 h.g25.c2270 (neg2 b441) b48

theorem d8072 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 41 ∨ ¬ v 414 ∨ v 441 ∨ ¬ v 477 ∨ v 40 ∨ ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b536 : ¬ v 536 := u2x0 h.g30.c2644 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b535 : ¬ v 535 := u2x0 h.g30.c2643 (neg2 b382)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b537 : v 537 := u5x3 h.g30.c2652 b40 b535 b536 b538
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b48 : v 48 := u2x1 h.g30.c2648 (neg2 b537)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b41) (neg2 b48)
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b41) (neg2 b48) (neg2 b49)
  exact u2x2 h.g26.c2273 (neg2 b442) b56

theorem d8073 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 2 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b478 : ¬ v 478 := u7x0 (d8071 v h) b40 (neg2 b2) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b299 : ¬ v 299 := u9x0 (d8072 v h) (neg2 b41) (neg2 b414) b441 (neg2 b477) b40 (neg2 b27) (neg2 b5) (neg2 b171)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x0 h.g6.c505 (neg2 b34) (neg2 b41) (neg2 b42)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  exact u2x2 h.g13.c1141 b75 b81

theorem d8074 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x0 h.g6.c505 (neg2 b34) (neg2 b41) (neg2 b42)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  exact u2x2 h.g13.c1141 b75 b81

theorem d8075 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : v 40 := u6x0 (d8073 v h) (neg2 b2) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b34 : ¬ v 34 := u5x0 (d8074 v h) (neg2 b42) (neg2 b2) (neg2 b5) (neg2 b171)
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b35 : v 35 := u5x0 h.g30.c2608 b519 b520 b521 b522
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b6 : v 6 := u5x0 h.g25.c2219 b419 b420 b421 b422
  have b52 : v 52 := u7x1 (d7888 v h) (neg2 b293) (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b56 : ¬ v 56 := u4x3 h.g6.c554 (neg2 b36) (neg2 b40) (neg2 b52)
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  exact u2x2 h.g26.c2273 (neg2 b442) b56

theorem d8076 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : v 40 := u6x0 (d8073 v h) (neg2 b2) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b477 : ¬ v 477 := u7x0 (d8075 v h) (neg2 b36) (neg2 b2) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b34 : ¬ v 34 := u6x1 (d8061 v h) (neg2 b50) (neg2 b2) (neg2 b67) (neg2 b5) (neg2 b171)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b347 : v 347 := u2x1 h.g30.c2594 (neg2 b518)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b29 : v 29 := u3x2 h.g28.c2446 (neg2 b478) (neg2 b347)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b35 : v 35 := u5x0 h.g30.c2608 b519 b520 b521 b522
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b6 : v 6 := u5x0 h.g25.c2219 b419 b420 b421 b422
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b441 : v 441 := u5x3 h.g26.c2274 b16 b439 b440 b442
  have b48 : ¬ v 48 := u4x3 h.g6.c526 (neg2 b36) (neg2 b40) (neg2 b44)
  exact u2x2 h.g25.c2270 (neg2 b441) b48

theorem d8077 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b36 : ¬ v 36 := u6x0 (d8076 v h) (neg2 b2) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b34 : v 34 := u6x0 (d8060 v h) b36 b26 b508 b412 (neg2 b171)
  have b50 : ¬ v 50 := u6x0 (d8061 v h) (neg2 b34) (neg2 b2) (neg2 b67) (neg2 b5) (neg2 b171)
  have b42 : ¬ v 42 := u5x1 (d8074 v h) (neg2 b34) (neg2 b2) (neg2 b5) (neg2 b171)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  exact u5x5 h.g28.c2471 b26 b483 b484 b485 b486

theorem d8078 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b486 : v 486 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b415 : ¬ v 415 := u1x0 (d7625 v h) 
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b2 : ¬ v 2 := u5x0 (d8077 v h) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  have b329 : ¬ v 329 := u2x1 h.g28.c2469 (neg2 b486)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b281 : v 281 := u8x0 (d4382 v h) b329 b420 b415 b419 (neg2 b25) b416 (neg2 b27)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8079 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b415 : ¬ v 415 := u1x0 (d7625 v h) 
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b2 : ¬ v 2 := u5x0 (d8077 v h) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b486 : ¬ v 486 := u5x0 (d8078 v h) (neg2 b27) (neg2 b5) b26 (neg2 b171)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b281 : ¬ v 281 := u2x1 h.g28.c2466 (neg2 b485)
  have b52 : v 52 := u7x1 (d7888 v h) (neg2 b293) (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b329 : v 329 := u8x1 (d4382 v h) b281 b420 b415 b419 (neg2 b25) b416 (neg2 b27)
  have b418 : v 418 := u5x4 h.g25.c2208 b3 b415 b416 b417
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8080 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ v 2 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b485 : v 485 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u4x0 (d8079 v h) (neg2 b5) b26 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b25 : v 25 := u3x2 h.g7.c610 (neg2 b67) (neg2 b74)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b281 : ¬ v 281 := u2x1 h.g28.c2466 (neg2 b485)
  have b52 : v 52 := u7x1 (d7888 v h) (neg2 b293) (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b94 : ¬ v 94 := u9x7 (d7664 v h) (neg2 b293) b412 b411 b580 b28 b26 b579 b8
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8081 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : ¬ v 27 := u4x0 (d8079 v h) (neg2 b5) b26 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b25 : v 25 := u3x2 h.g7.c610 (neg2 b67) (neg2 b74)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b485 : ¬ v 485 := u5x0 (d8080 v h) b2 (neg2 b5) b26 (neg2 b171)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  have b329 : ¬ v 329 := u2x1 h.g28.c2469 (neg2 b486)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8082 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b27 : ¬ v 27 := u4x0 (d8079 v h) (neg2 b5) b26 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u4x0 (d8081 v h) (neg2 b5) b26 (neg2 b171)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b341 : v 341 := u7x1 (d5448 v h) (neg2 b78) b62 b26 b27 (neg2 b5) (neg2 b2)
  exact u5x5 (d7725 v h) (neg2 b341) (neg2 b2) (neg2 b293) b135 (neg2 b171)

theorem d8083 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 6 ∨ ¬ v 341 ∨ ¬ v 2 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b135 : v 135 := u5x3 (d7725 v h) (neg2 b341) (neg2 b2) (neg2 b293) (neg2 b171)
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  exact u2x2 h.g13.c1141 b75 b81

theorem d8084 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 82 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 414 ∨ ¬ v 78 ∨ ¬ v 341 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b6 : v 6 := u3x2 h.g10.c893 (neg2 b171) (neg2 b78)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b206 : ¬ v 206 := u3x0 h.g12.c1034 (neg2 b82) b44
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8085 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 478 ∨ ¬ v 78 ∨ ¬ v 341 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b6 : v 6 := u3x2 h.g10.c893 (neg2 b171) (neg2 b78)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b3 : v 3 := u3x2 h.g7.c608 (neg2 b67) (neg2 b72)
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b8 : ¬ v 8 := u9x0 (d8084 v h) (neg2 b82) (neg2 b43) (neg2 b27) b414 (neg2 b78) (neg2 b341) b26 (neg2 b171)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b206 : ¬ v 206 := u3x0 h.g12.c1031 (neg2 b78) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b28 : ¬ v 28 := u4x1 h.g5.c462 (neg2 b27) (neg2 b43) (neg2 b44)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8086 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 206 ∨ v 414 ∨ ¬ v 78 ∨ ¬ v 341 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8087 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 25 ∨ ¬ v 136 ∨ v 418 ∨ ¬ v 50 ∨ v 489 ∨ ¬ v 6 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b415 : ¬ v 415 := u1x0 (d7625 v h) 
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b3 : v 3 := u5x0 h.g25.c2208 b415 b416 b417 b418
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : v 43 := u3x2 h.g10.c896 (neg2 b171) (neg2 b82)
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b42) (neg2 b43) (neg2 b50)
  exact u2x2 h.g28.c2481 (neg2 b490) b51

theorem d8088 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 341 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b6 : v 6 := u3x2 h.g10.c893 (neg2 b171) (neg2 b78)
  have b293 : ¬ v 293 := u5x0 (d8083 v h) (neg2 b6) (neg2 b341) (neg2 b2) (neg2 b171)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b135 : ¬ v 135 := u6x0 (d8085 v h) (neg2 b478) (neg2 b78) (neg2 b341) b26 (neg2 b171)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b28 : v 28 := u7x0 (d8086 v h) b206 b414 (neg2 b78) (neg2 b341) b26 (neg2 b171)
  have b41 : v 41 := u8x0 (d8087 v h) (neg2 b25) (neg2 b136) b418 (neg2 b50) b489 (neg2 b6) (neg2 b171)
  have b44 : ¬ v 44 := u4x3 h.g5.c451 (neg2 b25) (neg2 b28) (neg2 b41)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d8089 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 28 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 526 ∨ v 458 ∨ v 426 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b36)
  exact u4x4 (d6214 v h) (neg2 b171) b33 b35 b17

theorem d8090 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 526 ∨ v 458 ∨ v 426 ∨ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b44 : v 44 := u8x0 (d8089 v h) (neg2 b28) (neg2 b27) (neg2 b3) b526 b458 b426 (neg2 b171)
  have b43 : ¬ v 43 := u4x2 h.g5.c462 (neg2 b27) (neg2 b28) (neg2 b44)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b25 : ¬ v 25 := u4x0 h.g5.c451 (neg2 b28) (neg2 b41) (neg2 b44)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b41) (neg2 b44)
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  exact u2x2 h.g25.c2225 (neg2 b425) (neg2 b293)

theorem d8092 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 49 ∨ ¬ v 206 ∨ ¬ v 50 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b34 : v 34 := u6x0 (d8060 v h) b36 b26 b508 b412 (neg2 b171)
  have b81 : ¬ v 81 := u3x1 h.g12.c1033 (neg2 b206) b36
  have b33 : ¬ v 33 := u4x0 h.g6.c533 (neg2 b34) (neg2 b49) (neg2 b50)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  exact u3x3 h.g7.c611 (neg2 b67) (neg2 b75) b33

theorem d8093 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 206 ∨ ¬ v 50 ∨ ¬ v 44 ∨ ¬ v 135 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b36 : v 36 := u6x0 (d8092 v h) (neg2 b49) (neg2 b206) (neg2 b50) b26 (neg2 b171)
  have b35 : ¬ v 35 := u4x0 h.g6.c518 (neg2 b36) (neg2 b43) (neg2 b44)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d8094 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 44 ∨ v 582 ∨ v 554 ∨ v 610 ∨ ¬ v 135 ∨ ¬ v 341 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b375 : ¬ v 375 := u4x2 h.g40.c3549 (neg2 b67) (neg2 b135) (neg2 b413)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b206 : v 206 := u5x1 h.g11.c1012 b205 b207 b208 b209
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b49 : ¬ v 49 := u8x0 (d8093 v h) (neg2 b43) (neg2 b206) (neg2 b50) (neg2 b44) (neg2 b135) b26 (neg2 b171)
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  have b52 : v 52 := u3x2 h.g12.c1035 (neg2 b206) (neg2 b83)
  exact u4x4 h.g6.c574 (neg2 b43) (neg2 b44) (neg2 b51) (neg2 b52)

theorem d8095 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 8 ∨ ¬ v 44 ∨ v 582 ∨ v 554 ∨ v 610 ∨ ¬ v 135 ∨ ¬ v 3 ∨ v 458 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b486 : v 486 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b43 : v 43 := u3x2 h.g10.c896 (neg2 b171) (neg2 b82)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b43) (neg2 b44)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b329 : ¬ v 329 := u2x1 h.g28.c2469 (neg2 b486)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b206 : v 206 := u5x1 h.g11.c1012 b205 b207 b208 b209
  have b450 : v 450 := u5x4 h.g26.c2334 b17 b447 b448 b449
  have b49 : ¬ v 49 := u8x0 (d8093 v h) (neg2 b43) (neg2 b206) (neg2 b50) (neg2 b44) (neg2 b135) b26 (neg2 b171)
  exact u2x2 h.g26.c2333 (neg2 b450) b49

theorem d8096 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 341 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b78 : ¬ v 78 := u5x0 (d8088 v h) (neg2 b341) (neg2 b2) b26 (neg2 b171)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b3 : v 3 := u3x2 h.g7.c608 (neg2 b67) (neg2 b72)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : v 135 := u3x2 (d5671 v h) (neg2 b171) b136
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b28 : ¬ v 28 := u8x0 (d8090 v h) (neg2 b27) (neg2 b3) b526 b458 b426 b5 (neg2 b171)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b8 : v 8 := u9x0 (d8094 v h) (neg2 b44) b582 b554 b610 (neg2 b135) (neg2 b341) b26 (neg2 b171)
  have b486 : ¬ v 486 := u11x0 (d8095 v h) (neg2 b8) (neg2 b44) b582 b554 b610 (neg2 b135) (neg2 b3) b458 b26 (neg2 b171)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  exact u5x5 h.g23.c2104 b7 b391 b392 b393 b394

theorem d8097 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b78 : ¬ v 78 := u5x0 (d8088 v h) (neg2 b341) (neg2 b2) b26 (neg2 b171)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b3 : v 3 := u3x2 h.g7.c608 (neg2 b67) (neg2 b72)
  have b44 : ¬ v 44 := u5x0 (d8096 v h) (neg2 b341) (neg2 b2) b26 (neg2 b171)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b590 : ¬ v 590 := u3x0 h.g36.c3201 (neg2 b341) b44
  have b562 : ¬ v 562 := u3x0 h.g33.c2904 (neg2 b341) b44
  have b618 : ¬ v 618 := u3x0 h.g39.c3498 (neg2 b341) b44
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b276 : ¬ v 276 := u3x0 h.g15.c1298 (neg2 b57) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1308 (neg2 b79) b17
  have b35 : v 35 := u4x2 (d6214 v h) (neg2 b171) b33 b17
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u3x0 h.g26.c2317 (neg2 b323) b17
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d8098 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 275 ∨ ¬ v 445 ∨ ¬ v 27 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 477 ∨ v 5 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b9 : v 9 := u9x6 (d4124 v h) b275 b395 b396 b388 b387 b5 (neg2 b27) (neg2 b29)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d8099 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b27 : v 27 := u5x4 (d6087 v h) (neg2 b135) b444 b18 b26
  have b446 : ¬ v 446 := u3x0 h.g26.c2318 (neg2 b329) b18
  have b453 : v 453 := u5x3 h.g26.c2345 b18 b451 b452 b454
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2339 (neg2 b453)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b299 : ¬ v 299 := u9x0 (d8098 v h) b275 (neg2 b445) (neg2 b27) (neg2 b7) (neg2 b20) (neg2 b477) b5 (neg2 b171)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d8100 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 206 ∨ ¬ v 41 ∨ ¬ v 42 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b34 : v 34 := u6x0 (d8060 v h) b36 b26 b508 b412 (neg2 b171)
  have b81 : ¬ v 81 := u3x1 h.g12.c1033 (neg2 b206) b36
  have b33 : ¬ v 33 := u4x0 h.g6.c505 (neg2 b34) (neg2 b41) (neg2 b42)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  exact u3x3 h.g7.c611 (neg2 b67) (neg2 b75) b33

theorem d8101 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b7 : ¬ v 7 := u6x0 (d8099 v h) b17 (neg2 b20) (neg2 b2) b26 (neg2 b171)
  have b27 : v 27 := u8x7 (d6218 v h) b59 b17 b475 b448 b391 b476 b7
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  have b28 : ¬ v 28 := u4x1 h.g5.c490 (neg2 b27) (neg2 b51) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b206 : v 206 := u5x1 h.g11.c1012 b205 b207 b208 b209
  have b36 : v 36 := u6x0 (d8100 v h) (neg2 b206) (neg2 b41) (neg2 b42) b26 (neg2 b171)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x0 h.g6.c546 (neg2 b36) (neg2 b51) (neg2 b52)
  exact u4x4 (d6214 v h) (neg2 b171) b33 b35 b17

theorem d8102 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b3 : ¬ v 3 := u6x0 (d8101 v h) (neg2 b20) (neg2 b8) (neg2 b2) b26 (neg2 b171)
  have b72 : ¬ v 72 := u3x1 h.g7.c608 (neg2 b67) b3
  have b323 : ¬ v 323 := u3x1 h.g25.c2191 (neg2 b414) b3
  have b135 : ¬ v 135 := u2x0 h.g8.c737 b72
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d8103 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b20 : ¬ v 20 := u5x0 (d8102 v h) (neg2 b8) (neg2 b2) b26 (neg2 b171)
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b51 : ¬ v 51 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b52)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8104 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 374 ∨ v 554 ∨ ¬ v 477 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b28 : v 28 := u6x0 (d4164 v h) b554 b552 (neg2 b293) (neg2 b378) (neg2 b87)
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  exact u4x4 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b28) (neg2 b30)

theorem d8105 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 374 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b8 : ¬ v 8 := u4x0 (d8103 v h) (neg2 b2) b26 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b28 : v 28 := u9x4 (d7664 v h) (neg2 b293) b412 b411 b580 b26 b579 (neg2 b94) b8
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  exact u4x4 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b28) (neg2 b31)

theorem d8106 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b170 : ¬ v 170 := u3x0 h.g10.c884 (neg2 b57) b5
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b287 : ¬ v 287 := u2x1 h.g23.c2088 (neg2 b389)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b206 : ¬ v 206 := u4x1 h.g41.c3836 (neg2 b171) (neg2 b446) (neg2 b477)
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b87 : ¬ v 87 := u5x0 (d8104 v h) (neg2 b374) b554 (neg2 b477) (neg2 b171)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b94 : ¬ v 94 := u5x0 (d8105 v h) (neg2 b374) (neg2 b2) b26 (neg2 b171)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b28 : v 28 := u3x2 h.g38.c3407 (neg2 b609) (neg2 b293)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b33 : ¬ v 33 := u4x2 h.g5.c423 (neg2 b25) (neg2 b28) (neg2 b36)
  exact u3x3 h.g29.c2561 (neg2 b509) (neg2 b275) b33

theorem d8107 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b335 : ¬ v 335 := u4x0 (d8106 v h) (neg2 b2) b26 (neg2 b171)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b8 : ¬ v 8 := u4x0 (d8103 v h) (neg2 b2) b26 (neg2 b171)
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b28 : ¬ v 28 := u4x1 h.g5.c490 (neg2 b27) (neg2 b51) (neg2 b52)
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b94 : ¬ v 94 := u9x7 (d7664 v h) (neg2 b293) b412 b411 b580 b28 b26 b579 b8
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b206 : v 206 := u5x1 h.g11.c1012 b205 b207 b208 b209
  have b136 : ¬ v 136 := u4x0 h.g41.c3716 (neg2 b171) (neg2 b414) (neg2 b445)
  have b135 : v 135 := u3x2 (d5671 v h) (neg2 b171) b136
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b36 : v 36 := u6x0 (d8100 v h) (neg2 b206) (neg2 b41) (neg2 b42) b26 (neg2 b171)
  have b35 : ¬ v 35 := u4x0 h.g6.c546 (neg2 b36) (neg2 b51) (neg2 b52)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b18 : v 18 := u5x3 (d8057 v h) b35 (neg2 b41) (neg2 b329) (neg2 b171)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u3x3 h.g8.c749 (neg2 b135) (neg2 b75) b34

theorem d8108 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b341 : ¬ v 341 := u4x0 (d8097 v h) (neg2 b2) b26 (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b8 : ¬ v 8 := u4x0 (d8103 v h) (neg2 b2) b26 (neg2 b171)
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b335 : ¬ v 335 := u4x0 (d8106 v h) (neg2 b2) b26 (neg2 b171)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b28 : ¬ v 28 := u4x1 h.g5.c490 (neg2 b27) (neg2 b51) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b94 : ¬ v 94 := u9x7 (d7664 v h) (neg2 b293) b412 b411 b580 b28 b26 b579 b8
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b206 : v 206 := u5x1 h.g11.c1012 b205 b207 b208 b209
  have b41 : ¬ v 41 := u4x0 (d8107 v h) (neg2 b2) b26 (neg2 b171)
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b43 : v 43 := u3x2 h.g10.c896 (neg2 b171) (neg2 b82)
  have b44 : v 44 := u3x2 h.g12.c1034 (neg2 b206) (neg2 b82)
  exact u4x4 h.g6.c574 (neg2 b43) (neg2 b44) (neg2 b51) (neg2 b52)

theorem d8109 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 51 ∨ ¬ v 329 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b2 : ¬ v 2 := u3x0 (d8108 v h) b26 (neg2 b171)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b385 : v 385 := u5x3 h.g23.c2082 b2 b383 b384 b386
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b50 : ¬ v 50 := u4x2 h.g6.c568 (neg2 b42) (neg2 b43) (neg2 b51)
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b87 : ¬ v 87 := u5x0 (d8104 v h) (neg2 b374) b554 (neg2 b477) (neg2 b171)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b8 : ¬ v 8 := u4x1 h.g3.c294 (neg2 b6) (neg2 b51) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b94 : ¬ v 94 := u9x7 (d7664 v h) (neg2 b293) b412 b411 b580 b28 b26 b579 b8
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8110 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 331 ∨ ¬ v 293 ∨ ¬ v 329 ∨ v 330 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b621 : ¬ v 621 := u3x0 h.g40.c3531 (neg2 b293) b52
  have b565 : ¬ v 565 := u3x0 h.g33.c2937 (neg2 b293) b52
  have b593 : ¬ v 593 := u3x0 h.g37.c3234 (neg2 b293) b52
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  exact u6x6 h.g19.c1705 (neg2 b329) b330 b331 b332 b333 b334

theorem d8111 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b2 : ¬ v 2 := u3x0 (d8108 v h) b26 (neg2 b171)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b330 : ¬ v 330 := u3x0 h.g19.c1715 (neg2 b57) b2
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b385 : v 385 := u5x3 h.g23.c2082 b2 b383 b384 b386
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b87 : ¬ v 87 := u5x0 (d8104 v h) (neg2 b374) b554 (neg2 b477) (neg2 b171)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b42) (neg2 b43)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u6x0 (d8110 v h) b331 (neg2 b293) (neg2 b329) b330 (neg2 b171)
  have b51 : ¬ v 51 := u5x1 (d8109 v h) (neg2 b52) (neg2 b329) b26 (neg2 b171)
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8112 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b5 : ¬ v 5 := u3x0 (d8082 v h) b26 (neg2 b171)
  have b2 : ¬ v 2 := u3x0 (d8108 v h) b26 (neg2 b171)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b329 : ¬ v 329 := u3x0 (d8111 v h) b26 (neg2 b171)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b386 : v 386 := u5x4 h.g23.c2082 b2 b383 b384 b385
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b28 : v 28 := u7x0 (d8086 v h) b206 b414 (neg2 b78) (neg2 b341) b26 (neg2 b171)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b41 : v 41 := u8x0 (d8087 v h) (neg2 b25) (neg2 b136) b418 (neg2 b50) b489 (neg2 b6) (neg2 b171)
  have b44 : ¬ v 44 := u4x3 h.g5.c451 (neg2 b25) (neg2 b28) (neg2 b41)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b17 : ¬ v 17 := u4x0 h.g3.c311 (neg2 b20) (neg2 b25) (neg2 b28)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g5.c423 (neg2 b25) (neg2 b28) (neg2 b36)
  exact u4x4 (d6214 v h) (neg2 b171) b33 b35 b17

theorem d8113 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 482 ∨ ¬ v 50 ∨ ¬ v 136 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 418 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b20 : ¬ v 20 := u4x1 h.g3.c317 (neg2 b18) (neg2 b26) (neg2 b28)
  have b52 : ¬ v 52 := u4x3 h.g5.c485 (neg2 b26) (neg2 b28) (neg2 b50)
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b293 : ¬ v 293 := u2x1 h.g27.c2351 (neg2 b457)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b25 : v 25 := u5x0 h.g28.c2460 b479 b480 b481 b482
  have b41 : ¬ v 41 := u4x2 h.g5.c451 (neg2 b25) (neg2 b28) (neg2 b44)
  exact u8x8 (d8087 v h) b41 (neg2 b25) (neg2 b136) b418 (neg2 b50) b489 (neg2 b6) (neg2 b171)

theorem d8114 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 206 ∨ v 28 ∨ v 450 ∨ ¬ v 50 ∨ ¬ v 18 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  have b27 : ¬ v 27 := u4x1 h.g5.c484 (neg2 b26) (neg2 b50) (neg2 b51)
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b581 : ¬ v 581 := u3x0 h.g35.c3109 (neg2 b287) b27
  have b553 : ¬ v 553 := u3x0 h.g32.c2812 (neg2 b287) b27
  have b609 : ¬ v 609 := u3x0 h.g38.c3406 (neg2 b287) b27
  have b341 : v 341 := u2x1 h.g28.c2479 (neg2 b490)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8115 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ v 28 ∨ ¬ v 50 ∨ ¬ v 323 ∨ ¬ v 18 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : ¬ v 206 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b25 : ¬ v 25 := u7x0 (d8114 v h) b206 b28 b450 (neg2 b50) (neg2 b18) (neg2 b171)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d8116 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b386 : v 386 := u5x4 h.g23.c2082 b2 b383 b384 b385
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b28 : ¬ v 28 := u8x0 (d8113 v h) b482 (neg2 b50) (neg2 b136) (neg2 b18) (neg2 b6) b418 (neg2 b171)
  have b206 : v 206 := u6x0 (d8115 v h) b28 (neg2 b50) (neg2 b323) (neg2 b18) (neg2 b171)
  have b80 : v 80 := u2x1 h.g11.c1028 (neg2 b206)
  have b20 : v 20 := u3x2 h.g12.c1032 (neg2 b206) (neg2 b79)
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g12.c1035 (neg2 b206) b52
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b25 : ¬ v 25 := u4x0 h.g5.c477 (neg2 b26) (neg2 b49) (neg2 b50)
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  have b275 : ¬ v 275 := u2x1 h.g28.c2455 (neg2 b481)
  have b5 : ¬ v 5 := u7x2 (d7888 v h) (neg2 b293) b52 (neg2 b6) b424 b392 (neg2 b378)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  exact u5x5 h.g23.c2093 b5 b387 b388 b389 b390

theorem d8119 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 493 ∨ ¬ v 50 ∨ ¬ v 2 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  exact u2x2 h.g28.c2492 (neg2 b494) b53

theorem d8120 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 2 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b51 : ¬ v 51 := u4x3 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b482 : v 482 := u5x4 h.g28.c2460 b25 b479 b480 b481
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2457 (neg2 b482)
  have b323 : ¬ v 323 := u2x1 h.g28.c2458 (neg2 b482)
  have b293 : ¬ v 293 := u5x0 (d8083 v h) (neg2 b6) (neg2 b341) (neg2 b2) (neg2 b171)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b9 : ¬ v 9 := u5x0 (d8119 v h) b493 (neg2 b50) (neg2 b2) (neg2 b171)
  have b29 : ¬ v 29 := u7x5 (d4094 v h) b323 b5 (neg2 b67) b387 b9 (neg2 b27)
  have b299 : ¬ v 299 := u3x1 h.g23.c2060 (neg2 b374) b9
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8121 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 25 ∨ v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b2 : v 2 := u3x0 (d8116 v h) b329 (neg2 b171)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b325 : ¬ v 325 := u3x0 h.g19.c1681 (neg2 b80) b25
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b593 : ¬ v 593 := u3x0 h.g37.c3232 (neg2 b281) b50
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b324 : ¬ v 324 := u3x0 h.g19.c1670 (neg2 b57) b1
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d8123 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 323 ∨ ¬ v 478 ∨ ¬ v 374 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b29 : ¬ v 29 := u7x5 (d4094 v h) b323 b5 (neg2 b67) b387 b9 (neg2 b27)
  have b299 : ¬ v 299 := u3x1 h.g23.c2060 (neg2 b374) b9
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8124 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 28 ∨ v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b2 : v 2 := u3x0 (d8116 v h) b329 (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b230 : ¬ v 230 := u2x0 h.g13.c1113 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b50 : v 50 := u4x0 (d8121 v h) b25 b329 (neg2 b171)
  have b51 : ¬ v 51 := u4x3 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50)
  have b6 : ¬ v 6 := u5x1 (d8120 v h) (neg2 b50) b25 (neg2 b2) (neg2 b171)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b135 : v 135 := u3x1 (d5020 v h) (neg2 b171) b6
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b375 : ¬ v 375 := u4x2 h.g40.c3549 (neg2 b67) (neg2 b135) (neg2 b413)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b42 : ¬ v 42 := u4x2 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b43)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b581 : ¬ v 581 := u3x0 h.g35.c3107 (neg2 b275) b25
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b553 : ¬ v 553 := u3x0 h.g32.c2810 (neg2 b275) b25
  have b1 : ¬ v 1 := u4x0 h.g1.c141 (neg2 b2) (neg2 b49) (neg2 b50)
  have b76 : ¬ v 76 := u3x1 h.g8.c750 (neg2 b135) b42
  have b482 : v 482 := u5x4 h.g28.c2460 b25 b479 b480 b481
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b341 : v 341 := u2x1 h.g28.c2457 (neg2 b482)
  have b323 : ¬ v 323 := u2x1 h.g28.c2458 (neg2 b482)
  have b231 : ¬ v 231 := u2x0 h.g13.c1116 (neg2 b82)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b234 : ¬ v 234 := u2x0 h.g13.c1123 b101
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b233 : ¬ v 233 := u2x0 h.g13.c1120 b94
  have b44 : v 44 := u6x0 h.g13.c1126 b230 b231 b232 b233 b234
  have b9 : v 9 := u7x0 (d8123 v h) b323 (neg2 b478) (neg2 b374) b5 (neg2 b27) (neg2 b171)
  have b493 : v 493 := u5x1 (d8119 v h) (neg2 b9) (neg2 b50) (neg2 b2) (neg2 b171)
  have b293 : v 293 := u2x1 h.g28.c2487 (neg2 b493)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b7 : v 7 := u7x6 (d5432 v h) (neg2 b341) (neg2 b293) (neg2 b378) b136 b1 b6
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d8125 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 28 ∨ v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b25 : v 25 := u4x0 (d8124 v h) b28 b329 (neg2 b171)
  have b2 : v 2 := u3x0 (d8116 v h) b329 (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  have b27 : ¬ v 27 := u4x1 h.g5.c484 (neg2 b26) (neg2 b50) (neg2 b51)
  have b5 : ¬ v 5 := u4x1 h.g1.c148 (neg2 b2) (neg2 b50) (neg2 b51)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b170 : ¬ v 170 := u3x0 h.g10.c884 (neg2 b57) b5
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b18 : ¬ v 18 := u7x5 (d8114 v h) (neg2 b25) b206 b28 b450 (neg2 b50) (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b454 : v 454 := u5x4 h.g26.c2345 b18 b451 b452 b453
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b375 : ¬ v 375 := u4x2 h.g40.c3549 (neg2 b67) (neg2 b135) (neg2 b413)
  have b335 : v 335 := u2x1 h.g26.c2342 (neg2 b454)
  have b3 : v 3 := u3x2 h.g7.c608 (neg2 b67) (neg2 b72)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b554 : ¬ v 554 := u3x0 h.g32.c2820 (neg2 b335) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b478 : ¬ v 478 := u3x0 h.g28.c2445 (neg2 b335) b27
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2476 (neg2 b489)
  have b8 : v 8 := u6x1 (d8053 v h) (neg2 b477) b27 b424 b18 (neg2 b79)
  have b87 : ¬ v 87 := u5x0 (d8104 v h) (neg2 b374) b554 (neg2 b477) (neg2 b171)
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d8126 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u3x0 (d8116 v h) b329 (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b25 : v 25 := u4x0 (d8124 v h) b28 b329 (neg2 b171)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b324 : ¬ v 324 := u3x0 h.g19.c1670 (neg2 b57) b1
  have b50 : ¬ v 50 := u4x0 (d8125 v h) b28 b329 (neg2 b171)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b593 : ¬ v 593 := u3x0 h.g37.c3232 (neg2 b281) b50
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b325 : ¬ v 325 := u3x0 h.g19.c1680 (neg2 b79) b17
  have b35 : v 35 := u4x2 (d6214 v h) (neg2 b171) b33 b17
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d8127 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u3x0 (d8116 v h) b329 (neg2 b171)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b28 : v 28 := u3x0 (d8126 v h) b329 (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b25 : v 25 := u4x1 (d8121 v h) b50 b329 (neg2 b171)
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b27 : v 27 := u8x7 (d6218 v h) b59 b17 b475 b448 b391 b476 b7
  have b35 : v 35 := u4x2 (d6214 v h) (neg2 b171) b33 b17
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d8128 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b2 : v 2 := u3x0 (d8116 v h) b329 (neg2 b171)
  have b28 : v 28 := u3x0 (d8126 v h) b329 (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  have b50 : v 50 := u3x0 (d8127 v h) b329 (neg2 b171)
  have b52 : ¬ v 52 := u4x3 h.g5.c485 (neg2 b26) (neg2 b28) (neg2 b50)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b9 : ¬ v 9 := u5x0 (d8119 v h) b493 (neg2 b50) (neg2 b2) (neg2 b171)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b36 : v 36 := u7x1 (d6437 v h) (neg2 b341) b524 b373 (neg2 b378) b7 b9
  have b34 : ¬ v 34 := u4x2 h.g5.c429 (neg2 b26) (neg2 b28) (neg2 b36)
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b347 : v 347 := u2x1 h.g30.c2594 (neg2 b518)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b29 : v 29 := u3x2 h.g28.c2446 (neg2 b478) (neg2 b347)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b45 : ¬ v 45 := u4x3 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b44)
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d8129 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 7 ∨ ¬ v 299 ∨ ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b29 : ¬ v 29 := u4x1 h.g5.c486 (neg2 b26) (neg2 b50) (neg2 b53)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  exact u5x5 h.g28.c2493 b29 b491 b492 b493 b494

theorem d8130 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 517 ∨ ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b517 : v 517 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u2x1 h.g29.c2592 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b9 : v 9 := u5x0 (d8129 v h) b7 (neg2 b299) (neg2 b50) (neg2 b171)
  have b2 : ¬ v 2 := u5x3 (d8119 v h) (neg2 b9) b493 (neg2 b50) (neg2 b171)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b20 : v 20 := u3x2 h.g26.c2319 (neg2 b446) (neg2 b341)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d8131 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 2 ∨ ¬ v 517 ∨ ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b517 : v 517 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u2x1 h.g29.c2592 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b330 : ¬ v 330 := u3x0 h.g19.c1715 (neg2 b57) b2
  have b7 : v 7 := u4x0 (d8130 v h) (neg2 b517) (neg2 b50) (neg2 b171)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b20 : v 20 := u3x2 h.g26.c2319 (neg2 b446) (neg2 b341)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b293 : ¬ v 293 := u6x2 (d8110 v h) b52 b331 (neg2 b329) b330 (neg2 b171)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b27 : ¬ v 27 := u4x1 h.g5.c456 (neg2 b26) (neg2 b42) (neg2 b43)
  exact u5x5 h.g28.c2482 b27 b487 b488 b489 b490

theorem d8132 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 517 ∨ ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b517 : v 517 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b7 : v 7 := u4x0 (d8130 v h) (neg2 b517) (neg2 b50) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u2x1 h.g29.c2592 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b385 : v 385 := u5x3 h.g23.c2082 b2 b383 b384 b386
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b341 : ¬ v 341 := u5x0 (d8131 v h) b2 (neg2 b517) (neg2 b50) (neg2 b171)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b25 : v 25 := u5x0 h.g28.c2460 b479 b480 b481 b482
  have b29 : v 29 := u5x0 h.g28.c2493 b491 b492 b493 b494
  have b206 : ¬ v 206 := u4x1 h.g41.c3756 (neg2 b136) (neg2 b414) (neg2 b477)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b450 : v 450 := u7x3 (d8114 v h) (neg2 b25) b206 b28 (neg2 b50) (neg2 b18) (neg2 b171)
  exact u2x2 h.g26.c2333 (neg2 b450) b49

theorem d8133 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b517 : v 517 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b281 : ¬ v 281 := u2x1 h.g29.c2592 (neg2 b517)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b7 : v 7 := u4x0 (d8130 v h) (neg2 b517) (neg2 b50) (neg2 b171)
  have b2 : v 2 := u4x0 (d8132 v h) (neg2 b517) (neg2 b50) (neg2 b171)
  have b9 : ¬ v 9 := u5x0 (d8119 v h) b493 (neg2 b50) (neg2 b2) (neg2 b171)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b29 : ¬ v 29 := u4x1 h.g5.c486 (neg2 b26) (neg2 b50) (neg2 b53)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b25 : v 25 := u3x2 h.g28.c2443 (neg2 b478) (neg2 b323)
  exact u4x4 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d8135 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 2 ∨ ¬ v 34 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b385 : v 385 := u5x3 h.g23.c2082 b2 b383 b384 b386
  have b281 : ¬ v 281 := u2x1 h.g23.c2077 (neg2 b385)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b43 : ¬ v 43 := u4x3 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42)
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  exact u2x2 h.g28.c2478 (neg2 b489) b43

theorem d8137 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b517 : ¬ v 517 := u3x0 (d8133 v h) (neg2 b50) (neg2 b171)
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b49 : ¬ v 49 := u4x2 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b50)
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  exact u4x4 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d8138 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b517 : ¬ v 517 := u3x0 (d8133 v h) (neg2 b50) (neg2 b171)
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b33 : ¬ v 33 := u3x0 (d8137 v h) (neg2 b50) (neg2 b171)
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g6.c540 (neg2 b34) (neg2 b35) (neg2 b50)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b83 : ¬ v 83 := u3x1 h.g10.c897 (neg2 b171) b51
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b25 : v 25 := u3x2 h.g7.c610 (neg2 b67) (neg2 b74)
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d8139 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ ¬ v 25 ∨ ¬ v 34 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b389 : v 389 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b2 : v 2 := u4x1 (d8135 v h) (neg2 b35) (neg2 b34) (neg2 b171)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b276 : ¬ v 276 := u3x0 h.g15.c1298 (neg2 b57) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b42 : ¬ v 42 := u4x2 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b43)
  have b562 : ¬ v 562 := u3x0 h.g33.c2902 (neg2 b329) b42
  have b618 : ¬ v 618 := u3x0 h.g39.c3496 (neg2 b329) b42
  have b590 : ¬ v 590 := u3x0 h.g36.c3199 (neg2 b329) b42
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d8140 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 34 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b2 : v 2 := u4x1 (d8135 v h) (neg2 b35) (neg2 b34) (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b170 : ¬ v 170 := u3x0 h.g10.c884 (neg2 b57) b5
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b389 : ¬ v 389 := u4x0 (d8139 v h) (neg2 b25) (neg2 b34) (neg2 b171)
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b42 : ¬ v 42 := u4x3 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41)
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  exact u8x8 (d4233 v h) b37 b242 b614 b586 b241 b240 (neg2 b299) (neg2 b81)

theorem d8141 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 34 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b25 : ¬ v 25 := u3x0 (d8140 v h) (neg2 b34) (neg2 b171)
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b277 : ¬ v 277 := u3x0 h.g15.c1309 (neg2 b80) b25
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b562 : ¬ v 562 := u3x0 h.g33.c2902 (neg2 b329) b42
  have b618 : ¬ v 618 := u3x0 h.g39.c3496 (neg2 b329) b42
  have b590 : ¬ v 590 := u3x0 h.g36.c3199 (neg2 b329) b42
  have b2 : v 2 := u5x0 h.g23.c2082 b383 b384 b385 b386
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b276 : ¬ v 276 := u3x0 h.g15.c1298 (neg2 b57) b1
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d8142 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b25 : ¬ v 25 := u3x0 (d8140 v h) (neg2 b34) (neg2 b171)
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b42 : v 42 := u3x0 (d8141 v h) (neg2 b34) (neg2 b171)
  have b41 : ¬ v 41 := u4x2 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  exact u2x2 h.g14.c1279 b76 b82

theorem d8143 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 521 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b34 : ¬ v 34 := u2x0 (d8142 v h) (neg2 b171)
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b522 : v 522 := u5x4 h.g30.c2608 b35 b519 b520 b521
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u2x1 h.g30.c2606 (neg2 b522)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d8144 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b34 : ¬ v 34 := u2x0 (d8142 v h) (neg2 b171)
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b35 : v 35 := u3x0 (d8143 v h) b521 (neg2 b171)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b590 : ¬ v 590 := u3x0 h.g36.c3200 (neg2 b335) b43
  have b618 : ¬ v 618 := u3x0 h.g39.c3497 (neg2 b335) b43
  have b5 : v 5 := u5x0 h.g23.c2093 b387 b388 b389 b390
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b385 : v 385 := u5x3 h.g23.c2082 b2 b383 b384 b386
  have b276 : ¬ v 276 := u3x0 h.g15.c1298 (neg2 b57) b1
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  exact u2x2 h.g23.c2076 (neg2 b385) b275

theorem d8145 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b34 : ¬ v 34 := u2x0 (d8142 v h) (neg2 b171)
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b281 : ¬ v 281 := u2x1 h.g29.c2592 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b50 : ¬ v 50 := u2x0 (d8138 v h) (neg2 b171)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b25 : ¬ v 25 := u4x0 h.g5.c449 (neg2 b26) (neg2 b41) (neg2 b42)
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b325 : ¬ v 325 := u3x0 h.g19.c1681 (neg2 b80) b25
  have b35 : v 35 := u3x0 (d8143 v h) b521 (neg2 b171)
  have b335 : ¬ v 335 := u4x0 (d8144 v h) (neg2 b27) (neg2 b33) (neg2 b171)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b136 : ¬ v 136 := u4x0 h.g41.c3716 (neg2 b171) (neg2 b414) (neg2 b445)
  have b135 : v 135 := u3x2 (d5671 v h) (neg2 b171) b136
  have b2 : v 2 := u3x2 h.g8.c746 (neg2 b135) (neg2 b57)
  have b77 : ¬ v 77 := u3x1 h.g8.c751 (neg2 b135) b50
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b324 : ¬ v 324 := u2x0 h.g18.c1661 b77
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b49 : ¬ v 49 := u4x2 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b51)
  have b478 : ¬ v 478 := u3x0 h.g28.c2443 (neg2 b323) b25
  have b275 : ¬ v 275 := u9x0 (d7891 v h) (neg2 b323) b592 b620 b564 b49 b325 b324 (neg2 b79)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b9 : v 9 := u9x6 (d4124 v h) b275 b395 b396 b388 b387 b5 (neg2 b27) (neg2 b29)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d8146 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 33 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b34 : ¬ v 34 := u2x0 (d8142 v h) (neg2 b171)
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b27 : ¬ v 27 := u3x0 (d8145 v h) (neg2 b33) (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b25 : v 25 := u3x2 h.g7.c610 (neg2 b67) (neg2 b74)
  have b41 : ¬ v 41 := u4x2 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b42)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b170 : ¬ v 170 := u3x0 h.g10.c886 (neg2 b74) b27
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u2x1 h.g29.c2592 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b136 : ¬ v 136 := u4x0 h.g41.c3716 (neg2 b171) (neg2 b414) (neg2 b445)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b135 : v 135 := u3x2 (d5671 v h) (neg2 b171) b136
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b335 : ¬ v 335 := u2x1 h.g28.c2480 (neg2 b490)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b17 : v 17 := u5x0 h.g26.c2334 b447 b448 b449 b450
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  exact u8x8 (d4233 v h) b37 b242 b614 b586 b241 b240 (neg2 b299) (neg2 b81)

theorem d8147 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b34 : ¬ v 34 := u2x0 (d8142 v h) (neg2 b171)
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b27 : ¬ v 27 := u3x0 (d8145 v h) (neg2 b33) (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b25 : v 25 := u3x2 h.g7.c610 (neg2 b67) (neg2 b74)
  have b41 : ¬ v 41 := u4x2 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b42)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b445 : ¬ v 445 := u3x0 (d8146 v h) (neg2 b33) (neg2 b171)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b18 : v 18 := u3x2 h.g26.c2318 (neg2 b446) (neg2 b329)
  have b478 : ¬ v 478 := u3x0 h.g28.c2445 (neg2 b335) b27
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b450 : v 450 := u5x4 h.g26.c2334 b17 b447 b448 b449
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  exact u2x2 h.g27.c2366 (neg2 b462) b53

theorem d8148 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected z)
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b383 : ¬ v 383 := u2x0 h.g23.c2073 (neg2 b376)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b62 : ¬ v 62 := u2x0 (d8021 v h) (neg2 b171)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b58 : ¬ v 58 := u2x0 (d8069 v h) (neg2 b171)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b384 : ¬ v 384 := u2x0 h.g23.c2074 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b26 : v 26 := u2x0 (d8112 v h) (neg2 b171)
  have b329 : v 329 := u2x0 (d8128 v h) (neg2 b171)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b34 : ¬ v 34 := u2x0 (d8142 v h) (neg2 b171)
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b33 : ¬ v 33 := u2x0 (d8147 v h) (neg2 b171)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b2 : v 2 := u5x0 h.g23.c2082 b383 b384 b385 b386
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b25 : ¬ v 25 := u4x0 h.g5.c449 (neg2 b26) (neg2 b41) (neg2 b42)
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b478 : ¬ v 478 := u3x0 h.g28.c2443 (neg2 b323) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b9 : v 9 := u9x6 (d4124 v h) b275 b395 b396 b388 b387 b5 (neg2 b27) (neg2 b29)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d8150 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 374 ∨ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr z))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b59 : ¬ v 59 := u2x1 h.g13.c1142 b75
  have b372 : ¬ v 372 := u2x0 h.g23.c2037 (neg2 b81)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d8177 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 173 ∨ v 67 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b170 : ¬ v 170 := u3x0 h.g10.c884 (neg2 b57) b5
  have b172 : ¬ v 172 := u4x0 (d4752 v h) b68 b67 b5
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d8200 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 375 ∨ ¬ v 22 ∨ ¬ v 335 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b19 : v 19 := u3x2 h.g32.c2779 (neg2 b550) (neg2 b335)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d8210 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 40 ∨ ¬ v 317 ∨ ¬ v 37 ∨ ¬ v 299 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d8223 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 172 ∨ v 192 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b240 : ¬ v 240 := u2x0 h.g13.c1154 (neg2 b61)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b35 : ¬ v 35 := u4x2 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g4.c360 (neg2 b21) (neg2 b23) (neg2 b37)
  have b243 : ¬ v 243 := u5x0 (d4230 v h) b172 b35 b170 b171
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b194 : v 194 := u6x5 h.g11.c974 b35 b190 b191 b192 b193
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  exact u2x2 h.g11.c972 (neg2 b194) (neg2 b102)

theorem d8224 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 193 ∨ v 172 ∨ v 192 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b240 : ¬ v 240 := u2x0 h.g13.c1154 (neg2 b61)
  have b243 : ¬ v 243 := u5x0 (d4230 v h) b172 b35 b170 b171
  have b194 : v 194 := u6x5 h.g11.c974 b35 b190 b191 b192 b193
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : ¬ v 102 := u2x1 h.g11.c972 (neg2 b194)
  exact u2x2 h.g13.c1188 (neg2 b244) b102

theorem d8227 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 575 ∨ v 24 ∨ v 547 ∨ v 23 ∨ v 576 ∨ v 548 ∨ ¬ v 93 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b577 : ¬ v 577 := u3x0 h.g35.c3072 (neg2 b317) b24
  have b549 : ¬ v 549 := u3x0 h.g32.c2775 (neg2 b317) b24
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g32.c2782 (neg2 b550) (neg2 b359) b23

theorem d8228 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 547 ∨ v 23 ∨ v 611 ∨ v 19 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 86 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b575 : ¬ v 575 := u3x0 h.g35.c3055 (neg2 b382) b24
  have b317 : ¬ v 317 := u9x0 (d8227 v h) b575 b24 b547 b23 b576 b548 (neg2 b93) (neg2 b86)
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  have b311 : v 311 := u2x1 h.g35.c3065 (neg2 b577)
  exact u3x3 h.g32.c2774 (neg2 b549) (neg2 b311) b23

theorem d8252 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 51 ∨ ¬ v 104 ∨ ¬ v 173 ∨ ¬ v 69 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b244 : ¬ v 244 := u3x0 h.g13.c1194 (neg2 b104) b53
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d8253 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b36 : v 36 := u7x5 (d6837 v h) b241 b207 b244 b205 b206 b170
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b35 : v 35 := u5x2 (d4230 v h) (neg2 b243) b172 b170 b171
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b208 : v 208 := u3x1 (d5354 v h) (neg2 b173) b209
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d8258 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ v 413 ∨ v 414 ∨ v 4 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b571 : v 571 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b379 : ¬ v 379 := u3x1 h.g34.c3012 (neg2 b571) b10
  have b376 : ¬ v 376 := u3x1 h.g34.c3009 (neg2 b571) b4
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8259 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 49 ∨ ¬ v 97 ∨ ¬ v 305 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b591 : ¬ v 591 := u3x0 h.g36.c3214 (neg2 b371) b49
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b593 : ¬ v 593 := u3x0 h.g37.c3236 (neg2 b305) b54
  have b592 : v 592 := u4x3 (d4245 v h) (neg2 b97) b593 b591
  have b59 : ¬ v 59 := u3x1 h.g36.c3223 (neg2 b592) b49
  have b64 : ¬ v 64 := u3x1 h.g36.c3228 (neg2 b592) b54
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b399 : v 399 := u5x1 h.g24.c2126 b11 b400 b401 b402
  exact u2x2 h.g24.c2117 (neg2 b399) (neg2 b380)

theorem d8262 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 414 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr z))
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8263 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 149 ∨ v 18 ∨ v 78 ∨ v 147 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b172 : ¬ v 172 := u4x0 (d4826 v h) b136 b18 (neg2 b64)
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : ¬ v 93 := u2x1 h.g9.c803 (neg2 b148)
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d8264 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 414 ∨ v 243 ∨ v 147 ∨ v 10 ∨ v 413 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b411 : ¬ v 411 := u6x0 (d8263 v h) b149 b18 b78 b147 b12
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u2x2 h.g9.c803 (neg2 b148) (neg2 b93)

theorem d8285 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 70 ∨ v 69 ∨ ¬ v 63 ∨ v 139 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b136 : ¬ v 136 := u3x0 (d5167 v h) b67 b68
  have b71 : v 71 := u5x4 h.g7.c598 b67 b68 b69 b70
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b138 : ¬ v 138 := u2x1 h.g40.c3577 (neg2 b71)
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d8298 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 401 ∨ ¬ v 12 ∨ v 409 ∨ ¬ v 16 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  exact u4x4 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12) (neg2 b16)

theorem d8303 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 97 ∨ ¬ v 299 ∨ ¬ v 63 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b593 : ¬ v 593 := u3x0 h.g37.c3235 (neg2 b299) b53
  exact u4x4 (d4245 v h) (neg2 b97) b593 b591 b592

theorem d8310 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 508 ∨ ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g6.c557 (neg2 b37) (neg2 b40) (neg2 b53) (neg2 b56)

theorem d8311 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  exact u2x2 h.g24.c2149 b376 b60

theorem d8312 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  exact u2x2 h.g30.c2653 b380 b64

theorem d8318 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  exact u2x2 h.g26.c2275 b377 b61

theorem d8320 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  exact u2x2 h.g33.c2950 b381 b65

theorem d8321 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 184 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d8322 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b3 : ¬ v 3 := u4x0 (d8321 v h) b184 (neg2 b508) (neg2 b611)
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b69 : v 69 := u5x2 (d8285 v h) b68 b70 (neg2 b63) b139
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u6x6 h.g7.c656 b3 b105 b106 b107 b108 b109

theorem d8323 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 3 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b69 : v 69 := u5x2 (d8285 v h) b68 b70 (neg2 b63) b139
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b100 : ¬ v 100 := u2x1 h.g7.c668 (neg2 b114)
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b200 : ¬ v 200 := u2x0 h.g11.c990 (neg2 b77)
  have b201 : ¬ v 201 := u2x0 h.g11.c991 b79
  have b51 : ¬ v 51 := u4x3 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b203 : v 203 := u6x4 h.g11.c1002 b51 b200 b201 b202 b204
  exact u2x2 h.g11.c998 (neg2 b203) b55

theorem d8324 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 173 ∨ ¬ v 138 ∨ ¬ v 35 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d8326 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 3 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b69 : v 69 := u5x2 (d8285 v h) b68 b70 (neg2 b63) b139
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b100 : ¬ v 100 := u2x1 h.g7.c668 (neg2 b114)
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b200 : ¬ v 200 := u2x0 h.g11.c990 (neg2 b77)
  have b201 : ¬ v 201 := u2x0 h.g11.c991 b79
  have b51 : ¬ v 51 := u4x2 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g6.c558 (neg2 b38) (neg2 b39) (neg2 b54)
  have b203 : v 203 := u6x4 h.g11.c1002 b51 b200 b201 b202 b204
  exact u2x2 h.g11.c998 (neg2 b203) b55

theorem d8327 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 446 ∨ v 414 ∨ ¬ v 24 ∨ v 443 ∨ v 23 ∨ v 14 ∨ v 411 ∨ ¬ v 16 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b10 : v 10 := u3x2 h.g24.c2178 (neg2 b412) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  exact u4x4 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21) (neg2 b24)

theorem d8328 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b16 : v 16 := u3x0 (d8322 v h) (neg2 b508) (neg2 b611)
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b360 : ¬ v 360 := u2x0 h.g22.c1937 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b130 : ¬ v 130 := u2x0 h.g8.c714 (neg2 b77)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b131 : ¬ v 131 := u2x0 h.g8.c715 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b411 : ¬ v 411 := u3x0 h.g24.c2166 (neg2 b371) b3
  have b571 : ¬ v 571 := u3x0 h.g34.c3008 (neg2 b371) b3
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b69 : v 69 := u5x2 (d8285 v h) b68 b70 (neg2 b63) b139
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b35) (neg2 b39)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b49 : ¬ v 49 := u4x0 (d8323 v h) b3 (neg2 b508) (neg2 b611)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b91 : ¬ v 91 := u5x0 (d8324 v h) (neg2 b173) (neg2 b138) (neg2 b35) (neg2 b34)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b54 : ¬ v 54 := u4x0 (d8326 v h) b3 (neg2 b508) (neg2 b611)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b134 : v 134 := u6x5 h.g8.c726 b49 b130 b131 b132 b133
  have b104 : ¬ v 104 := u2x1 h.g8.c724 (neg2 b134)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b311 : ¬ v 311 := u10x0 (d8327 v h) b446 b414 (neg2 b24) b443 b23 b14 b411 (neg2 b16) (neg2 b63)
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b572 : v 572 := u5x2 h.g34.c2999 (neg2 b92) b571 b573 b574
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b10 : v 10 := u3x2 h.g34.c3021 (neg2 b572) (neg2 b63)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  exact u4x4 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21) (neg2 b24)

theorem d8329 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 411 ∨ v 373 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b3 : v 3 := u3x0 (d8328 v h) (neg2 b508) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b184 : v 184 := u4x1 (d8321 v h) (neg2 b3) (neg2 b508) (neg2 b611)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b18 : ¬ v 18 := u4x0 h.g4.c347 (neg2 b22) (neg2 b34) (neg2 b38)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b381 : ¬ v 381 := u3x1 h.g23.c2045 (neg2 b372) b13
  have b412 : v 412 := u13x8 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b411 b135 b4 b6
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  exact u3x3 h.g24.c2180 (neg2 b412) (neg2 b65) b14

theorem d8330 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 10 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b3 : v 3 := u3x0 (d8328 v h) (neg2 b508) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b184 : v 184 := u4x1 (d8321 v h) (neg2 b3) (neg2 b508) (neg2 b611)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  exact u6x6 h.g14.c1236 b21 b255 b256 b257 b258 b259

theorem d8331 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b3 : v 3 := u3x0 (d8328 v h) (neg2 b508) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b184 : v 184 := u4x1 (d8321 v h) (neg2 b3) (neg2 b508) (neg2 b611)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b16 : v 16 := u3x0 (d8322 v h) (neg2 b508) (neg2 b611)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b9 : ¬ v 9 := u4x0 h.g0.c25 (neg2 b15) (neg2 b10) (neg2 b16)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b17 : ¬ v 17 := u4x0 (d8330 v h) (neg2 b10) (neg2 b508) (neg2 b611)
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b411 : v 411 := u5x1 (d8329 v h) b17 b373 (neg2 b508) (neg2 b611)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b23 : ¬ v 23 := u4x1 h.g4.c362 (neg2 b22) (neg2 b38) (neg2 b39)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u10x10 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)

theorem d8332 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 411 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b39 : v 39 := u3x0 (d8320 v h) (neg2 b508) (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b3 : v 3 := u3x0 (d8328 v h) (neg2 b508) (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b184 : v 184 := u4x1 (d8321 v h) (neg2 b3) (neg2 b508) (neg2 b611)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b23 : ¬ v 23 := u4x1 h.g4.c362 (neg2 b22) (neg2 b38) (neg2 b39)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u10x10 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)

theorem d8333 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b3 : v 3 := u3x0 (d8328 v h) (neg2 b508) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b184 : v 184 := u4x1 (d8321 v h) (neg2 b3) (neg2 b508) (neg2 b611)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d8334 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x0 (d8311 v h) (neg2 b508) (neg2 b611)
  have b38 : v 38 := u3x0 (d8312 v h) (neg2 b508) (neg2 b611)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b35 : v 35 := u3x0 (d8318 v h) (neg2 b508) (neg2 b611)
  have b3 : v 3 := u3x0 (d8328 v h) (neg2 b508) (neg2 b611)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b184 : v 184 := u4x1 (d8321 v h) (neg2 b3) (neg2 b508) (neg2 b611)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b10 : ¬ v 10 := u3x0 (d8331 v h) (neg2 b508) (neg2 b611)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b22 : v 22 := u3x0 (d8333 v h) (neg2 b508) (neg2 b611)
  have b18 : ¬ v 18 := u4x0 h.g4.c347 (neg2 b22) (neg2 b34) (neg2 b38)
  have b411 : ¬ v 411 := u4x1 (d8332 v h) (neg2 b22) (neg2 b508) (neg2 b611)
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  exact u13x13 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b411 b135 b4 b6

theorem d8335 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 444 ∨ ¬ v 100 ∨ ¬ v 38 ∨ v 18 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  exact u12x12 (d5058 v h) b78 b292 b340 b138 b291 b339 b289 b337 b443 b135 b444 b6

theorem d8336 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 284 ∨ v 278 ∨ v 332 ∨ v 326 ∨ v 11 ∨ ¬ v 38 ∨ v 18 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inl z))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b276 : ¬ v 276 := u3x0 h.g15.c1300 (neg2 b73) b17
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b64 : ¬ v 64 := u3x1 h.g24.c2179 (neg2 b412) b12
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b372 : ¬ v 372 := u3x0 h.g23.c2044 (neg2 b380) b11
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b35 : ¬ v 35 := u7x0 (d8335 v h) b444 (neg2 b100) (neg2 b38) b18 (neg2 b22) (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b243 : ¬ v 243 := u5x0 (d4230 v h) b172 b35 b170 b171
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b6 : v 6 := u3x2 h.g24.c2176 (neg2 b412) (neg2 b61)
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x2 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b38)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b10 : v 10 := u3x2 h.g24.c2178 (neg2 b412) (neg2 b63)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d8337 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 5 ∨ v 292 ∨ v 288 ∨ v 290 ∨ ¬ v 2 ∨ ¬ v 173 ∨ v 289 := by
  apply Classical.byContradiction
  intro rejected
  have b453 : v 453 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b287 : v 287 := u2x1 h.g26.c2339 (neg2 b453)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b291 : v 291 := u6x4 h.g15.c1378 (neg2 b287) b288 b289 b290 b292
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  exact u3x3 h.g10.c910 (neg2 b173) (neg2 b96) b43

theorem d8338 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 244 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 173 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b291 : v 291 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b125 : ¬ v 125 := u2x0 h.g8.c700 (neg2 b76)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b126 : ¬ v 126 := u2x0 h.g8.c701 b58
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b19 : v 19 := u3x2 h.g16.c1412 (neg2 b291) (neg2 b93)
  have b128 : ¬ v 128 := u2x0 h.g8.c707 (neg2 b96)
  have b163 : ¬ v 163 := u2x0 h.g9.c845 (neg2 b96)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b164 : v 164 := u9x5 (d5729 v h) (neg2 b43) (neg2 b19) (neg2 b22) b160 b161 b163 (neg2 b5) (neg2 b2)
  have b46 : ¬ v 46 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43)
  have b99 : v 99 := u2x1 h.g9.c847 (neg2 b164)
  have b127 : ¬ v 127 := u2x0 h.g8.c705 b46
  have b10 : v 10 := u3x2 h.g13.c1190 (neg2 b244) (neg2 b99)
  have b129 : v 129 := u6x5 h.g8.c712 b41 b125 b126 b127 b128
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b98 : v 98 := u2x1 h.g8.c709 (neg2 b129)
  exact u3x3 h.g13.c1189 (neg2 b244) (neg2 b98) b9

theorem d8339 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ v 412 ∨ ¬ v 5 ∨ v 340 ∨ v 336 ∨ v 284 ∨ v 338 ∨ v 4 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b329 : ¬ v 329 := u3x1 h.g26.c2318 (neg2 b446) b18
  have b339 : v 339 := u6x4 h.g19.c1750 (neg2 b335) b336 b337 b338 b340
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b169 : v 169 := u9x5 (d6646 v h) (neg2 b51) (neg2 b22) b166 (neg2 b19) b168 b165 (neg2 b5) (neg2 b2)
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b99 : v 99 := u2x1 h.g10.c861 (neg2 b169)
  exact u3x3 h.g15.c1373 (neg2 b286) (neg2 b99) b4

theorem d8341 (v : Nat → Prop) (h : Inputs v) : v 364 ∨ v 435 ∨ v 403 ∨ v 404 ∨ v 576 ∨ v 436 ∨ v 14 ∨ v 13 ∨ ¬ v 61 ∨ v 17 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b364 : ¬ v 364 := fun z => rejected (Or.inl z)
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inl z))
  have b403 : ¬ v 403 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b316 : v 316 := u10x1 (d6587 v h) (neg2 b84) b364 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  have b311 : v 311 := u2x1 h.g35.c3065 (neg2 b577)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b406 : v 406 := u5x4 h.g24.c2137 b13 b403 b404 b405
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b323 : v 323 := u2x1 h.g24.c2134 (neg2 b406)
  have b329 : v 329 := u2x1 h.g25.c2260 (neg2 b438)
  have b328 : v 328 := u6x5 h.g18.c1660 (neg2 b323) b324 b325 b326 b327
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b41 : v 41 := u3x2 h.g19.c1704 (neg2 b328) (neg2 b103)
  have b42 : v 42 := u3x2 h.g19.c1749 (neg2 b334) (neg2 b103)
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d8342 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 364 ∨ ¬ v 244 := by
  apply Classical.byContradiction
  intro rejected
  have b316 : v 316 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b55 : v 55 := u3x2 h.g18.c1604 (neg2 b316) (neg2 b104)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b47 : v 47 := u3x2 h.g22.c1976 (neg2 b364) (neg2 b103)
  exact u4x4 h.g6.c584 (neg2 b45) (neg2 b47) (neg2 b53) (neg2 b55)

theorem d8343 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 38 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b100 : ¬ v 100 := u11x0 (d8336 v h) b284 b278 b332 b326 b11 (neg2 b38) b18 (neg2 b22) b411 (neg2 b611)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b276 : ¬ v 276 := u3x0 h.g15.c1300 (neg2 b73) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b243 : ¬ v 243 := u5x0 (d4230 v h) b172 b35 b170 b171
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b23 : ¬ v 23 := u4x1 h.g4.c362 (neg2 b22) (neg2 b38) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b454 : ¬ v 454 := u8x0 (d6733 v h) b337 b340 b338 (neg2 b173) b336 (neg2 b5) (neg2 b2)
  have b453 : ¬ v 453 := u8x0 (d8337 v h) (neg2 b5) b292 b288 b290 (neg2 b2) (neg2 b173) b289
  have b452 : v 452 := u5x2 h.g26.c2345 b18 b451 b453 b454
  have b60 : ¬ v 60 := u2x1 h.g26.c2338 (neg2 b452)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b291 : ¬ v 291 := u9x0 (d8338 v h) (neg2 b6) (neg2 b5) (neg2 b244) (neg2 b3) (neg2 b2) (neg2 b173) (neg2 b22) (neg2 b611)
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u13x0 (d8339 v h) b412 (neg2 b5) b340 b336 b284 b338 b4 (neg2 b2) b18 (neg2 b22) b411 (neg2 b611)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b364 : v 364 := u13x0 (d8341 v h) b435 b403 b404 b576 b436 b14 b13 (neg2 b61) b17 b18 (neg2 b34) (neg2 b611)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b316 : ¬ v 316 := u3x0 (d8342 v h) (neg2 b364) (neg2 b244)
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b405 : v 405 := u5x3 h.g24.c2137 b13 b403 b404 b406
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b281 : v 281 := u2x1 h.g25.c2257 (neg2 b437)
  have b280 : v 280 := u6x5 h.g14.c1288 (neg2 b275) b276 b277 b278 b279
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b49 : v 49 := u3x2 h.g15.c1332 (neg2 b280) (neg2 b104)
  have b50 : v 50 := u3x2 h.g15.c1377 (neg2 b286) (neg2 b104)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d8344 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 38 ∨ v 18 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b205 : ¬ v 205 := u3x0 (d6527 v h) b171 b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b36 : v 36 := u7x5 (d6837 v h) b241 b207 b244 b205 b206 b170
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b20 : ¬ v 20 := u4x0 h.g4.c356 (neg2 b22) (neg2 b36) (neg2 b38)
  exact u3x3 (d4959 v h) (neg2 b173) b209 b20

theorem d8345 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b100 : ¬ v 100 := u11x0 (d8336 v h) b284 b278 b332 b326 b11 (neg2 b38) b18 (neg2 b22) b411 (neg2 b611)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b35 : v 35 := u7x0 (d8343 v h) (neg2 b38) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b244 : v 244 := u5x0 (d8344 v h) (neg2 b38) b18 (neg2 b22) (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b27 : v 27 := u11x10 (d5753 v h) b136 b444 b19 b289 b337 b443 b336 b288 b135 b6
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b154 : v 154 := u6x5 h.g9.c822 b26 b150 b151 b152 b153
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b10 : v 10 := u3x2 h.g13.c1190 (neg2 b244) (neg2 b99)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d8346 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 412 ∨ v 6 ∨ v 4 ∨ v 18 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b334 : ¬ v 334 := u3x0 h.g19.c1745 (neg2 b99) b4
  have b286 : ¬ v 286 := u3x0 h.g15.c1373 (neg2 b99) b4
  exact u13x13 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b411 b135 b4 b6

theorem d8347 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 451 ∨ v 6 ∨ v 452 ∨ v 448 ∨ v 17 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b453 : v 453 := u5x3 h.g26.c2345 b18 b451 b452 b454
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d8348 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 6 ∨ v 452 ∨ v 448 ∨ v 17 ∨ v 18 ∨ ¬ v 34 ∨ v 411 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b414 : ¬ v 414 := u9x0 (d8347 v h) b451 b6 b452 b448 b17 b18 (neg2 b34) (neg2 b33)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b454 : v 454 := u5x4 h.g26.c2345 b18 b451 b452 b453
  have b450 : v 450 := u5x4 h.g26.c2334 b17 b447 b448 b449
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d8349 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 412 ∨ v 544 ∨ v 6 ∨ v 4 ∨ v 543 ∨ ¬ v 85 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u3x3 h.g31.c2729 (neg2 b545) (neg2 b281) b4

theorem d8350 (v : Nat → Prop) (h : Inputs v) : v 412 ∨ v 544 ∨ v 6 ∨ v 444 ∨ v 443 ∨ v 4 ∨ v 543 ∨ ¬ v 85 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b412 : ¬ v 412 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b335 : ¬ v 335 := u8x0 (d8349 v h) b412 b544 b6 b4 b543 (neg2 b85) b411
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b545 : ¬ v 545 := u3x0 h.g31.c2730 (neg2 b287) b6
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u3x3 h.g31.c2737 (neg2 b546) (neg2 b329) b4

theorem d8351 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 544 ∨ v 6 ∨ v 444 ∨ v 443 ∨ v 4 ∨ v 543 ∨ ¬ v 85 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b446 : ¬ v 446 := u3x0 h.g26.c2318 (neg2 b329) b18
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g31.c2730 (neg2 b545) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d8352 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ ¬ v 12 ∨ ¬ v 60 ∨ v 448 ∨ v 444 ∨ ¬ v 377 ∨ v 17 ∨ v 310 ∨ v 338 ∨ ¬ v 3 ∨ v 336 ∨ v 306 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b545 : v 545 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b35 : v 35 := u3x2 h.g39.c3430 (neg2 b611) (neg2 b377)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  have b287 : ¬ v 287 := u3x1 h.g31.c2730 (neg2 b545) b6
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b450 : v 450 := u5x4 h.g26.c2334 b17 b447 b448 b449
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b49)
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b621 : ¬ v 621 := u3x0 h.g40.c3533 (neg2 b305) b54
  have b97 : ¬ v 97 := u3x1 h.g17.c1551 (neg2 b309) b54
  have b619 : ¬ v 619 := u3x0 h.g39.c3513 (neg2 b377) b51
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  exact u6x6 h.g19.c1750 (neg2 b335) b336 b337 b338 b339 b340

theorem d8353 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 17 ∨ v 310 ∨ v 543 ∨ ¬ v 64 ∨ v 306 ∨ v 18 ∨ ¬ v 34 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b35 : v 35 := u3x2 h.g39.c3430 (neg2 b611) (neg2 b377)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b60 : v 60 := u9x0 (d8348 v h) b6 b452 b448 b17 b18 (neg2 b34) b411 (neg2 b33)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b412 : v 412 := u9x0 (d8350 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b411
  have b12 : v 12 := u3x2 h.g24.c2179 (neg2 b412) (neg2 b64)
  have b545 : ¬ v 545 := u14x0 (d8352 v h) (neg2 b12) (neg2 b60) b448 b444 (neg2 b377) b17 b310 b338 (neg2 b3) b336 b306 (neg2 b34) (neg2 b611)
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b616 : ¬ v 616 := u3x0 h.g39.c3479 (neg2 b60) b42
  have b615 : ¬ v 615 := u3x0 h.g39.c3471 (neg2 b377) b43
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b618 : ¬ v 618 := u3x0 h.g39.c3500 (neg2 b353) b46
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b292 : v 292 := u6x5 h.g15.c1378 (neg2 b287) b288 b289 b290 b291
  exact u2x2 h.g16.c1416 (neg2 b292) b103

theorem d8354 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 35 ∨ ¬ v 61 ∨ v 575 ∨ v 358 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b99 : ¬ v 99 := u7x0 (d8346 v h) b412 b6 b4 b18 b411 (neg2 b611)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b354 : ¬ v 354 := u3x0 h.g21.c1899 (neg2 b75) b38
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b97 : v 97 := u2x1 h.g21.c1917 (neg2 b357)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b50 : ¬ v 50 := u4x2 h.g6.c540 (neg2 b34) (neg2 b35) (neg2 b51)
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b577 : ¬ v 577 := u3x0 h.g35.c3067 (neg2 b281) b18
  have b167 : v 167 := u6x3 h.g10.c864 b50 b165 b166 b168 b169
  have b104 : ¬ v 104 := u3x1 h.g15.c1377 (neg2 b286) b50
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d8355 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 17 ∨ ¬ v 102 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b306 : ¬ v 306 := u3x0 h.g17.c1527 (neg2 b75) b38
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b61 : v 61 := u10x0 (d8353 v h) b17 b310 b543 (neg2 b64) b306 b18 (neg2 b34) b411 (neg2 b611)
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b99 : ¬ v 99 := u7x0 (d8346 v h) b412 b6 b4 b18 b411 (neg2 b611)
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b546 : ¬ v 546 := u10x0 (d8354 v h) (neg2 b35) (neg2 b61) b575 b358 b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  have b281 : ¬ v 281 := u3x1 h.g31.c2729 (neg2 b545) b4
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b96 : v 96 := u2x1 h.g17.c1545 (neg2 b309)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b42 : ¬ v 42 := u4x2 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b43)
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b162 : v 162 := u6x3 h.g9.c850 b42 b160 b161 b163 b164
  have b103 : ¬ v 103 := u3x1 h.g19.c1749 (neg2 b334) b42
  have b46 : v 46 := u2x1 h.g9.c843 (neg2 b162)
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b43) (neg2 b46)
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d8356 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 5 ∨ v 199 ∨ ¬ v 334 ∨ ¬ v 244 ∨ ¬ v 2 ∨ v 197 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b316 : v 316 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : v 334 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b55 : v 55 := u3x2 h.g18.c1604 (neg2 b316) (neg2 b104)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b42 : v 42 := u3x2 h.g19.c1749 (neg2 b334) (neg2 b103)
  have b47 : ¬ v 47 := u4x1 h.g6.c584 (neg2 b45) (neg2 b53) (neg2 b55)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 h.g11.c988 b43 b195 b196 b197 b198 b199

theorem d8357 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 546 ∨ v 178 ∨ v 14 ∨ v 451 ∨ v 292 ∨ ¬ v 61 ∨ v 575 ∨ v 310 ∨ ¬ v 244 ∨ v 314 ∨ v 290 ∨ v 332 ∨ v 4 ∨ v 543 ∨ ¬ v 64 ∨ v 306 ∨ v 18 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b99 : ¬ v 99 := u3x1 h.g19.c1745 (neg2 b334) b4
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b453 : ¬ v 453 := u8x0 (d8337 v h) (neg2 b5) b292 b288 b290 (neg2 b2) (neg2 b173) b289
  have b452 : v 452 := u5x2 h.g26.c2345 b18 b451 b453 b454
  have b60 : ¬ v 60 := u2x1 h.g26.c2338 (neg2 b452)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b316 : ¬ v 316 := u8x0 (d8356 v h) (neg2 b5) b199 (neg2 b334) (neg2 b244) (neg2 b2) b197 (neg2 b611)
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b96 : v 96 := u2x1 h.g17.c1545 (neg2 b309)
  have b43 : ¬ v 43 := u9x0 (d5729 v h) (neg2 b19) (neg2 b22) b160 b161 b164 b163 (neg2 b5) (neg2 b2)
  exact u3x3 h.g10.c910 (neg2 b173) (neg2 b96) b43

theorem d8358 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 438 ∨ v 546 ∨ v 178 ∨ v 14 ∨ v 575 ∨ ¬ v 244 ∨ v 284 ∨ v 362 ∨ v 4 ∨ ¬ v 2 ∨ v 360 ∨ v 543 ∨ v 18 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b200 : ¬ v 200 := u2x0 h.g11.c990 (neg2 b77)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b201 : ¬ v 201 := u2x0 h.g11.c991 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b577 : ¬ v 577 := u3x0 h.g35.c3067 (neg2 b281) b18
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b60 : ¬ v 60 := u3x1 h.g31.c2721 (neg2 b544) b4
  have b65 : ¬ v 65 := u3x1 h.g31.c2725 (neg2 b544) b14
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b364 : v 364 := u5x2 (d4240 v h) b362 (neg2 b359) b361 b360
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  have b50 : v 50 := u3x2 h.g15.c1377 (neg2 b286) (neg2 b104)
  have b55 : ¬ v 55 := u4x3 h.g6.c584 (neg2 b45) (neg2 b47) (neg2 b53)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  exact u6x6 h.g11.c1002 b51 b200 b201 b202 b203 b204

theorem d8359 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 340 ∨ v 292 ∨ ¬ v 61 ∨ v 443 ∨ v 290 ∨ v 338 ∨ ¬ v 64 ∨ v 18 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b12 : v 12 := u3x2 h.g24.c2179 (neg2 b412) (neg2 b64)
  have b6 : v 6 := u3x2 h.g24.c2176 (neg2 b412) (neg2 b61)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d8360 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 178 ∨ v 14 ∨ v 451 ∨ v 292 ∨ ¬ v 61 ∨ v 575 ∨ v 310 ∨ ¬ v 244 ∨ v 314 ∨ v 290 ∨ v 332 ∨ v 4 ∨ v 543 ∨ ¬ v 64 ∨ v 306 ∨ v 18 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  exact u20x20 (d8357 v h) (neg2 b329) b546 b178 b14 b451 b292 (neg2 b61) b575 b310 (neg2 b244) b314 b290 b332 b4 b543 (neg2 b64) b306 b18 (neg2 b22) (neg2 b611)

theorem d8361 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 244 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b354 : ¬ v 354 := u3x0 h.g21.c1899 (neg2 b75) b38
  have b306 : ¬ v 306 := u3x0 h.g17.c1527 (neg2 b75) b38
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b61 : v 61 := u10x0 (d8353 v h) b17 b310 b543 (neg2 b64) b306 b18 (neg2 b34) b411 (neg2 b611)
  have b35 : ¬ v 35 := u8x0 (d8355 v h) b17 (neg2 b102) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b412 : ¬ v 412 := u11x0 (d8359 v h) b340 b292 (neg2 b61) b443 b290 b338 (neg2 b64) b18 (neg2 b22) (neg2 b611)
  have b329 : ¬ v 329 := u19x0 (d8360 v h) b178 b14 b451 b292 (neg2 b61) b575 b310 (neg2 b244) b314 b290 b332 b4 b543 (neg2 b64) b306 b18 (neg2 b22) (neg2 b611)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b577 : ¬ v 577 := u3x0 h.g35.c3067 (neg2 b281) b18
  have b546 : v 546 := u15x2 (d8358 v h) (neg2 b281) b438 b178 b14 b575 (neg2 b244) b284 b362 b4 (neg2 b2) b360 b543 b18 (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b359 : ¬ v 359 := u3x1 h.g31.c2741 (neg2 b546) b14
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b99 : ¬ v 99 := u3x1 h.g15.c1373 (neg2 b286) b4
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b97 : v 97 := u2x1 h.g21.c1917 (neg2 b357)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  exact u9x9 (d6646 v h) (neg2 b51) (neg2 b22) b166 (neg2 b19) b168 b169 b165 (neg2 b5) (neg2 b2)

theorem d8362 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 178 ∨ v 14 ∨ v 451 ∨ ¬ v 61 ∨ v 340 ∨ v 292 ∨ ¬ v 17 ∨ v 310 ∨ ¬ v 244 ∨ v 314 ∨ v 290 ∨ v 284 ∨ v 362 ∨ v 338 ∨ v 332 ∨ v 4 ∨ v 543 ∨ ¬ v 64 ∨ v 306 ∨ v 18 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b577 : ¬ v 577 := u3x0 h.g35.c3067 (neg2 b281) b18
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b454 : ¬ v 454 := u8x0 (d6733 v h) b337 b340 b338 (neg2 b173) b336 (neg2 b5) (neg2 b2)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b452 : v 452 := u5x2 h.g26.c2345 b18 b451 b453 b454
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b60 : ¬ v 60 := u2x1 h.g26.c2338 (neg2 b452)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b329 : ¬ v 329 := u19x0 (d8360 v h) b178 b14 b451 b292 (neg2 b61) b575 b310 (neg2 b244) b314 b290 b332 b4 b543 (neg2 b64) b306 b18 (neg2 b22) (neg2 b611)
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b546 : v 546 := u15x2 (d8358 v h) (neg2 b281) b438 b178 b14 b575 (neg2 b244) b284 b362 b4 (neg2 b2) b360 b543 b18 (neg2 b611)
  exact u3x3 h.g31.c2741 (neg2 b546) (neg2 b359) b14

theorem d8363 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 244 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : v 17 := u7x0 (d8361 v h) (neg2 b244) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b306 : ¬ v 306 := u3x0 h.g17.c1527 (neg2 b75) b38
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b281 : ¬ v 281 := u23x0 (d8362 v h) b178 b14 b451 (neg2 b61) b340 b292 (neg2 b17) b310 (neg2 b244) b314 b290 b284 b362 b338 b332 b4 b543 (neg2 b64) b306 b18 (neg2 b22) (neg2 b611)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b575 : v 575 := u19x6 (d8360 v h) (neg2 b329) b178 b14 b451 b292 (neg2 b61) b310 (neg2 b244) b314 b290 b332 b4 b543 (neg2 b64) b306 b18 (neg2 b22) (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b376 : ¬ v 376 := u3x1 h.g34.c3050 (neg2 b575) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b452 : ¬ v 452 := u2x0 h.g26.c2338 (neg2 b60)
  have b453 : ¬ v 453 := u8x0 (d8337 v h) (neg2 b5) b292 b288 b290 (neg2 b2) (neg2 b173) b289
  exact u5x5 h.g26.c2345 b18 b451 b452 b453 b454

theorem d8364 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 576 ∨ v 5 ∨ ¬ v 102 ∨ v 314 ∨ v 332 ∨ ¬ v 2 ∨ v 312 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u2x2 h.g35.c3065 (neg2 b577) b311

theorem d8365 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 244 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b17 : v 17 := u7x0 (d8361 v h) (neg2 b244) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b35 : v 35 := u7x0 (d8363 v h) (neg2 b244) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b329 : ¬ v 329 := u11x0 (d8364 v h) b576 b5 (neg2 b102) b314 b332 (neg2 b2) b312 b18 (neg2 b34) (neg2 b611)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b575 : v 575 := u10x3 (d8354 v h) (neg2 b546) (neg2 b35) (neg2 b61) b358 b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b39 : v 39 := u3x2 h.g39.c3434 (neg2 b611) (neg2 b381)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d8366 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 575 ∨ v 419 ∨ v 6 ∨ ¬ v 35 ∨ v 412 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 284 ∨ v 362 ∨ ¬ v 2 ∨ v 360 ∨ v 227 ∨ v 18 ∨ ¬ v 34 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b419 : ¬ v 419 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b282 : ¬ v 282 := u3x0 h.g15.c1345 (neg2 b73) b18
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b577 : ¬ v 577 := u3x0 h.g35.c3067 (neg2 b281) b18
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b36 : v 36 := u6x0 h.g12.c1112 b225 b226 b227 b228 b229
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b44 : v 44 := u3x2 h.g12.c1055 (neg2 b209) (neg2 b103)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  exact u5x5 h.g25.c2219 b6 b419 b420 b421 b422

theorem d8367 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b227 : ¬ v 227 := u2x0 h.g12.c1105 b38
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b330 : ¬ v 330 := u3x0 h.g19.c1717 (neg2 b73) b18
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b17 : v 17 := u7x0 (d8361 v h) (neg2 b244) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b35 : v 35 := u7x0 (d8363 v h) (neg2 b244) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b61 : ¬ v 61 := u7x0 (d8365 v h) (neg2 b244) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b329 : v 329 := u17x0 (d8366 v h) b575 b419 b6 (neg2 b35) b412 (neg2 b17) (neg2 b102) b284 b362 (neg2 b2) b360 b227 b18 (neg2 b34) b411 (neg2 b611)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b576 : v 576 := u11x1 (d8364 v h) (neg2 b329) b5 (neg2 b102) b314 b332 (neg2 b2) b312 b18 (neg2 b34) (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b453 : v 453 := u5x3 h.g26.c2345 b18 b451 b452 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b43 : ¬ v 43 := u4x3 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b198 : v 198 := u6x4 h.g11.c988 b43 b195 b196 b197 b199
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d8368 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b205 : ¬ v 205 := u3x0 (d6527 v h) b171 b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b38 : ¬ v 38 := u6x0 (d8345 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b344 : ¬ v 344 := u2x0 h.g20.c1819 b90
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  have b244 : ¬ v 244 := u6x0 (d8367 v h) b18 (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b36 : v 36 := u7x5 (d6837 v h) b241 b207 b244 b205 b206 b170
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b35 : v 35 := u5x2 (d4230 v h) (neg2 b243) b172 b170 b171
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b98 : ¬ v 98 := u12x0 (d5850 v h) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b476 b7
  exact u2x2 h.g8.c681 (neg2 b119) b98

theorem d8369 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 209 ∨ v 244 ∨ v 205 ∨ v 170 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b36 : v 36 := u7x5 (d6837 v h) b241 b207 b244 b205 b206 b170
  exact u4x4 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d8370 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ v 240 ∨ v 205 ∨ v 170 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b71 : ¬ v 71 := u2x0 h.g40.c3697 (neg2 b243)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b173 : ¬ v 173 := u8x0 (d8369 v h) b209 b244 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d8371 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 67 ∨ v 17 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d8372 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ ¬ v 35 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b244 : v 244 := u7x0 (d8370 v h) b240 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b227 : ¬ v 227 := u2x0 h.g12.c1105 b38
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b208 : v 208 := u3x1 (d5354 v h) (neg2 b173) b209
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b580 : v 580 := u8x0 (d7648 v h) b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b30 : v 30 := u3x2 h.g35.c3104 (neg2 b580) (neg2 b64)
  exact u4x4 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b28) (neg2 b30)

theorem d8373 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 444 ∨ v 316 ∨ v 364 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 101 ∨ ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 93 ∨ v 360 ∨ v 342 ∨ v 336 ∨ v 312 ∨ v 294 ∨ v 288 ∨ v 135 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b27 : v 27 := u11x10 (d5753 v h) b136 b444 b19 b289 b337 b443 b336 b288 b135 b6
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b213 : v 213 := u12x6 (d6300 v h) (neg2 b69) b221 b211 b25 b220 b210 b223 b20 (neg2 b18) b7 (neg2 b2)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d8374 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 65 ∨ v 118 ∨ v 108 ∨ v 98 ∨ ¬ v 35 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  exact u9x9 (d7688 v h) b98 b3 b118 b108 b58 (neg2 b6) b25 (neg2 b65) (neg2 b27)

theorem d8375 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 209 ∨ ¬ v 35 ∨ ¬ v 173 ∨ ¬ v 102 ∨ v 360 ∨ v 342 ∨ v 336 ∨ v 312 ∨ v 294 ∨ v 288 ∨ v 135 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b137 : ¬ v 137 := u20x0 (d8373 v h) b444 b316 b364 (neg2 b2) (neg2 b36) (neg2 b101) (neg2 b35) (neg2 b69) (neg2 b93) b360 b342 b336 b312 b294 b288 b135 (neg2 b18) (neg2 b34) (neg2 b611)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b27 : ¬ v 27 := u8x0 (d8374 v h) (neg2 b6) (neg2 b65) b118 b108 b98 (neg2 b35) (neg2 b611)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  exact u11x11 (d6346 v h) b87 b221 b211 b213 b223 b20 b220 b210 (neg2 b18) b7 (neg2 b2)

theorem d8376 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 12 ∨ v 218 ∨ v 8 ∨ v 20 ∨ v 223 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d8377 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b18 : v 18 := u5x0 (d8368 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b244 : v 244 := u7x0 (d8370 v h) b240 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b209 : v 209 := u6x0 (d8372 v h) (neg2 b35) (neg2 b18) (neg2 b34) (neg2 b22) (neg2 b611)
  have b2 : ¬ v 2 := u15x0 (d8375 v h) (neg2 b209) (neg2 b35) (neg2 b173) (neg2 b102) b360 b342 b336 b312 b294 b288 b135 (neg2 b18) (neg2 b34) (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b87 : v 87 := u8x0 (d8376 v h) (neg2 b12) b218 b8 b20 b223 (neg2 b22) (neg2 b611)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b444 : v 444 := u11x2 (d6381 v h) (neg2 b87) (neg2 b101) b339 b291 b289 b337 b443 b336 b288 b27
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b414 : ¬ v 414 := u4x2 h.g41.c3732 (neg2 b138) (neg2 b173) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3731 (neg2 b138) (neg2 b173) (neg2 b444)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b10 : v 10 := u3x2 h.g24.c2178 (neg2 b412) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  exact u4x4 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b21) (neg2 b22)

theorem d8378 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b18 : v 18 := u5x0 (d8368 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b244 : v 244 := u7x0 (d8370 v h) b240 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b330 : ¬ v 330 := u2x0 h.g19.c1712 (neg2 b64)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b282 : ¬ v 282 := u2x0 h.g15.c1340 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b209 : v 209 := u6x0 (d8372 v h) (neg2 b35) (neg2 b18) (neg2 b34) (neg2 b22) (neg2 b611)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b2 : ¬ v 2 := u15x0 (d8375 v h) (neg2 b209) (neg2 b35) (neg2 b173) (neg2 b102) b360 b342 b336 b312 b294 b288 b135 (neg2 b18) (neg2 b34) (neg2 b611)
  have b332 : ¬ v 332 := u3x0 h.g19.c1730 (neg2 b84) b2
  have b284 : ¬ v 284 := u3x0 h.g15.c1358 (neg2 b84) b2
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b27 : v 27 := u6x0 (d8377 v h) (neg2 b35) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b12 : ¬ v 12 := u8x1 (d8376 v h) b87 b218 b8 b20 b223 (neg2 b22) (neg2 b611)
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8379 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 12 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 556 ∨ ¬ v 61 ∨ v 95 ∨ ¬ v 84 ∨ ¬ v 173 ∨ v 358 ∨ v 310 ∨ v 555 ∨ v 539 ∨ v 354 ∨ v 306 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b309 : ¬ v 309 := u3x0 h.g17.c1547 (neg2 b92) b12
  have b357 : ¬ v 357 := u3x0 h.g21.c1919 (neg2 b92) b12
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b557 : ¬ v 557 := u2x0 h.g33.c2850 b305
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b558 : ¬ v 558 := u2x0 h.g33.c2858 b353
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b88 : ¬ v 88 := u5x0 h.g32.c2825 b555 b556 b557 b558
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u9x9 (d6239 v h) b88 b95 b81 b250 b245 (neg2 b6) b10 b9 (neg2 b5)

theorem d8380 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 87 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 39 ∨ v 223 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u11x11 (d6346 v h) b87 b221 b211 b213 b223 b20 b220 b210 (neg2 b18) b7 (neg2 b2)

theorem d8381 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 20 ∨ ¬ v 27 ∨ v 556 ∨ ¬ v 39 ∨ ¬ v 61 ∨ v 95 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b244 : v 244 := u7x0 (d8370 v h) b240 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b348 : ¬ v 348 := u2x0 h.g21.c1847 (neg2 b64)
  have b300 : ¬ v 300 := u2x0 h.g17.c1475 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b555 : ¬ v 555 := u2x0 h.g32.c2826 b380
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b354 : ¬ v 354 := u3x0 h.g21.c1899 (neg2 b75) b38
  have b306 : ¬ v 306 := u3x0 h.g17.c1527 (neg2 b75) b38
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b2 : ¬ v 2 := u9x0 (d8380 v h) b87 (neg2 b36) b20 (neg2 b39) b223 (neg2 b18) (neg2 b34) (neg2 b611)
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b12 : v 12 := u16x1 (d8379 v h) (neg2 b92) (neg2 b29) (neg2 b27) b556 (neg2 b61) b95 (neg2 b84) (neg2 b173) b358 b310 b555 b539 b354 b306 (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g2.c195 (neg2 b12) (neg2 b22) (neg2 b24)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  exact u12x12 (d6878 v h) (neg2 b88) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37

theorem d8382 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 27 ∨ v 556 ∨ ¬ v 39 ∨ ¬ v 61 ∨ v 95 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b87 : v 87 := u11x0 (d8381 v h) b20 (neg2 b27) b556 (neg2 b39) (neg2 b61) b95 (neg2 b18) (neg2 b34) (neg2 b22) (neg2 b611)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d8383 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 94 ∨ ¬ v 69 ∨ v 139 ∨ v 135 ∨ ¬ v 34 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d8384 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 39 ∨ ¬ v 61 ∨ ¬ v 69 ∨ v 139 ∨ v 330 ∨ v 282 ∨ v 135 ∨ ¬ v 18 ∨ ¬ v 34 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u12x12 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d8385 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 39 ∨ ¬ v 61 ∨ ¬ v 64 ∨ ¬ v 18 ∨ ¬ v 34 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b282 : ¬ v 282 := u2x0 h.g15.c1340 (neg2 b64)
  have b330 : ¬ v 330 := u2x0 h.g19.c1712 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u15x0 (d8384 v h) (neg2 b94) (neg2 b20) (neg2 b27) (neg2 b39) (neg2 b61) (neg2 b69) b139 b330 b282 b135 (neg2 b18) (neg2 b34) b411 (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b412 : v 412 := u12x8 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b411 b330 b282
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b12 : v 12 := u3x2 h.g24.c2179 (neg2 b412) (neg2 b64)
  have b6 : v 6 := u3x2 h.g24.c2176 (neg2 b412) (neg2 b61)
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d8386 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b35 : ¬ v 35 := u5x0 (d8378 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b556 : ¬ v 556 := u3x0 h.g32.c2845 (neg2 b61) b35
  have b18 : v 18 := u5x0 (d8368 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b244 : v 244 := u7x0 (d8370 v h) b240 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b330 : ¬ v 330 := u2x0 h.g19.c1712 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b282 : ¬ v 282 := u2x0 h.g15.c1340 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b354 : ¬ v 354 := u3x0 h.g21.c1899 (neg2 b75) b38
  have b306 : ¬ v 306 := u3x0 h.g17.c1527 (neg2 b75) b38
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b20 : v 20 := u10x0 (d8382 v h) (neg2 b27) b556 (neg2 b39) (neg2 b61) b95 (neg2 b18) (neg2 b34) (neg2 b22) (neg2 b611)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b25 : ¬ v 25 := u15x0 (d8384 v h) (neg2 b94) (neg2 b20) (neg2 b27) (neg2 b39) (neg2 b61) (neg2 b69) b139 b330 b282 b135 (neg2 b18) (neg2 b34) b411 (neg2 b611)
  have b26 : v 26 := u10x0 (d8385 v h) (neg2 b20) (neg2 b27) (neg2 b39) (neg2 b61) (neg2 b64) (neg2 b18) (neg2 b34) b411 (neg2 b611)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b309 : ¬ v 309 := u3x0 h.g17.c1549 (neg2 b94) b30
  have b357 : ¬ v 357 := u3x0 h.g21.c1921 (neg2 b94) b30
  have b88 : ¬ v 88 := u14x0 (d6815 v h) b241 (neg2 b102) b342 b294 b205 b295 b343 b206 b475 b28 b476 b36 b170
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  have b21 : v 21 := u6x0 h.g14.c1236 b255 b256 b257 b258 b259
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d8387 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b18 : v 18 := u5x0 (d8368 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b244 : v 244 := u7x0 (d8370 v h) b240 b205 b170 (neg2 b18) (neg2 b34) (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b35 : ¬ v 35 := u5x0 (d8378 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b27 : ¬ v 27 := u5x0 (d8386 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b2 : ¬ v 2 := u9x0 (d8380 v h) b87 (neg2 b36) b20 (neg2 b39) b223 (neg2 b18) (neg2 b34) (neg2 b611)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b19 : v 19 := u9x0 (d6513 v h) (neg2 b61) b444 b443 b575 b20 b475 (neg2 b93) b476
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b3 : v 3 := u6x0 h.g7.c656 b105 b106 b107 b108 b109
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d8388 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 540 ∨ v 539 ∨ v 358 ∨ v 310 ∨ ¬ v 92 ∨ ¬ v 84 ∨ ¬ v 60 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b309 : ¬ v 309 := u3x0 h.g17.c1547 (neg2 b92) b12
  have b357 : ¬ v 357 := u3x0 h.g21.c1919 (neg2 b92) b12
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d8389 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 252 ∨ v 253 ∨ ¬ v 30 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b16 : ¬ v 16 := u4x1 h.g2.c195 (neg2 b12) (neg2 b22) (neg2 b24)
  have b10 : ¬ v 10 := u4x0 h.g2.c219 (neg2 b12) (neg2 b29) (neg2 b30)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 h.g14.c1222 b10 b250 b251 b252 b253 b254

theorem d8390 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 30 ∨ v 507 ∨ ¬ v 61 ∨ v 27 ∨ ¬ v 39 ∨ ¬ v 18 ∨ ¬ v 24 ∨ v 20 ∨ v 304 ∨ v 352 ∨ ¬ v 102 ∨ v 189 ∨ ¬ v 29 ∨ ¬ v 64 ∨ ¬ v 84 ∨ v 475 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b26 : ¬ v 26 := u4x2 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b30)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b86 : ¬ v 86 := u12x0 (d6374 v h) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b39)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b12 : ¬ v 12 := u8x0 (d8389 v h) b252 b253 (neg2 b30) (neg2 b24) (neg2 b29) (neg2 b22) (neg2 b611)
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b540 : v 540 := u9x1 (d8388 v h) b12 b539 b358 b310 (neg2 b92) (neg2 b84) (neg2 b60) (neg2 b611)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b2 : v 2 := u3x2 h.g31.c2680 (neg2 b540) (neg2 b60)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b378 : ¬ v 378 := u8x0 (d6887 v h) (neg2 b93) b475 b444 b576 b476 b19 b20
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b483 : ¬ v 483 := u2x0 h.g28.c2461 b378
  have b487 : ¬ v 487 := u2x0 h.g28.c2472 b378
  have b456 : ¬ v 456 := u2x0 h.g26.c2349 (neg2 b62)
  have b455 : v 455 := u11x5 (d6191 v h) b483 b26 b20 b487 b456 b488 b484 b27 (neg2 b5) (neg2 b2)
  have b443 : ¬ v 443 := u5x0 (d7328 v h) b411 b412 (neg2 b173) (neg2 b138)
  have b377 : ¬ v 377 := u9x0 (d7311 v h) b443 b19 b444 b576 b27 b476 b20 (neg2 b93)
  exact u2x2 h.g26.c2346 (neg2 b455) b377

theorem d8391 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 61 ∨ v 27 ∨ ¬ v 39 ∨ ¬ v 18 ∨ v 20 ∨ v 94 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b507 : ¬ v 507 := u5x0 (d7081 v h) b476 b475 (neg2 b209) (neg2 b244)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b29 : v 29 := u8x7 (d5557 v h) b376 b242 b67 b206 b208 b240 b25
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b138 : ¬ v 138 := u20x0 (d8390 v h) (neg2 b30) b507 (neg2 b61) b27 (neg2 b39) (neg2 b18) (neg2 b24) b20 b304 b352 (neg2 b102) b189 (neg2 b29) (neg2 b64) (neg2 b84) b475 (neg2 b22) b411 (neg2 b611)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b7 : v 7 := u12x10 (d6300 v h) (neg2 b69) b221 b211 b25 b220 b210 b213 b223 b20 (neg2 b18) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u9x9 (d6513 v h) b19 (neg2 b61) b444 b443 b575 b20 b475 (neg2 b93) b476

theorem d8392 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 91 ∨ ¬ v 18 ∨ v 20 ∨ v 328 ∨ v 280 ∨ ¬ v 36 ∨ v 223 ∨ v 213 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ v 324 ∨ v 276 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b7 : v 7 := u12x10 (d6300 v h) (neg2 b69) b221 b211 b25 b220 b210 b213 b223 b20 (neg2 b18) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b372 : ¬ v 372 := u3x0 h.g23.c2046 (neg2 b382) b15
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b323 : ¬ v 323 := u7x1 (d4624 v h) b1 b325 (neg2 b84) b328 b324 (neg2 b91)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d8393 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 18 ∨ v 20 ∨ v 328 ∨ v 280 ∨ ¬ v 36 ∨ v 223 ∨ v 213 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ v 324 ∨ v 276 ∨ v 67 ∨ v 135 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b2 : ¬ v 2 := u16x0 (d8392 v h) (neg2 b91) (neg2 b18) b20 b328 b280 (neg2 b36) b223 b213 (neg2 b64) (neg2 b69) b25 b324 b276 (neg2 b22) (neg2 b611)
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : ¬ v 138 := u3x0 h.g9.c768 (neg2 b91) b2
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d8394 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 35 ∨ v 26 ∨ v 108 ∨ v 20 ∨ ¬ v 244 ∨ ¬ v 29 ∨ ¬ v 209 ∨ ¬ v 36 ∨ v 223 ∨ v 218 ∨ v 87 ∨ ¬ v 69 ∨ v 67 ∨ v 135 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b12 : ¬ v 12 := u8x1 (d8376 v h) b87 b218 b8 b20 b223 (neg2 b22) (neg2 b611)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b109 : v 109 := u6x5 h.g7.c656 b3 b105 b106 b107 b108
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  exact u3x3 h.g13.c1189 (neg2 b244) (neg2 b98) b9

theorem d8395 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 39 ∨ v 26 ∨ v 108 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 244 ∨ ¬ v 29 ∨ ¬ v 209 ∨ ¬ v 36 ∨ v 223 ∨ v 218 ∨ v 213 ∨ ¬ v 69 ∨ v 25 ∨ v 67 ∨ v 135 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b2 : v 2 := u17x0 (d8394 v h) (neg2 b35) b26 b108 b20 (neg2 b244) (neg2 b29) (neg2 b209) (neg2 b36) b223 b218 b87 (neg2 b69) b67 b135 (neg2 b22) (neg2 b611)
  have b7 : v 7 := u12x10 (d6300 v h) (neg2 b69) b221 b211 b25 b220 b210 b213 b223 b20 (neg2 b18) (neg2 b2)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  exact u6x6 h.g10.c932 b5 b175 b176 b177 b178 b179

theorem d8396 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 27 ∨ ¬ v 39 ∨ ¬ v 18 ∨ v 179 ∨ v 20 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 223 ∨ v 213 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b7 : v 7 := u12x10 (d6300 v h) (neg2 b69) b221 b211 b25 b220 b210 b213 b223 b20 (neg2 b18) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

end Cached8101.AsymSevenEight
