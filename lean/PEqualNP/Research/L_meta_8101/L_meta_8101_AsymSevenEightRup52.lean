import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup51

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d22201 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b20 : v 20 := u5x0 (d22200 v h) (neg2 b5) (neg2 b35) (neg2 b445) b444
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b158 : v 158 := u7x3 (d21271 v h) b243 b78 b17 b34 (neg2 b20) b58
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  exact u3x3 (d9463 v h) b6 (neg2 b92) (neg2 b69)

theorem d22202 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 5 ∨ ¬ v 35 ∨ v 208 ∨ ¬ v 69 ∨ v 289 ∨ v 58 ∨ ¬ v 287 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b44 : ¬ v 44 := u7x0 (d20014 v h) b98 b91 b58 b124 (neg2 b20) (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b103 : ¬ v 103 := u4x1 (d18963 v h) b44 b207 b208
  have b292 : v 292 := u6x1 (d18853 v h) (neg2 b287) b291 (neg2 b84) b289 b5
  exact u2x2 h.g16.c1416 (neg2 b292) b103

theorem d22203 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 35 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b540 : ¬ v 540 := u1x0 (d22074 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b301 : ¬ v 301 := u1x0 (d22073 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b5 : ¬ v 5 := u4x0 (d22201 v h) (neg2 b35) (neg2 b445) b444
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b20 : ¬ v 20 := u9x0 (d22202 v h) b5 (neg2 b35) b208 (neg2 b69) b289 b58 (neg2 b287) b207
  have b100 : ¬ v 100 := u3x0 (d21548 v h) b20 (neg2 b69)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b539 : ¬ v 539 := u5x4 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b335 : ¬ v 335 := u3x1 h.g31.c2697 (neg2 b542) b5
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b457 : v 457 := u4x1 (d18934 v h) b458 b20 b377
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  have b43 : ¬ v 43 := u3x0 (d18669 v h) (neg2 b44) (neg2 b35)
  have b508 : ¬ v 508 := u6x4 (d19465 v h) (neg2 b411) (neg2 b61) b374 b375 b373
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d18920 v h) (neg2 b299) b304 b9 b303 b301 (neg2 b84)

theorem d22204 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b327 : ¬ v 327 := u2x0 (d21849 v h) b68
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : ¬ v 5 := u4x0 (d22201 v h) (neg2 b35) (neg2 b445) b444
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b20 : ¬ v 20 := u9x0 (d22202 v h) b5 (neg2 b35) b208 (neg2 b69) b289 b58 (neg2 b287) b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b6 : v 6 := u4x0 (d22203 v h) (neg2 b35) (neg2 b445) b444
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b21 : ¬ v 21 := u4x1 (d19384 v h) b33 b18 (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b508 : v 508 := u7x5 (d21232 v h) (neg2 b69) (neg2 b63) b21 b507 b444 (neg2 b173)
  have b323 : ¬ v 323 := u6x0 (d19117 v h) b325 (neg2 b69) b327 (neg2 b137) b328
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b377 : ¬ v 377 := u11x2 (d15135 v h) (neg2 b22) b373 (neg2 b38) b5 b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u6x6 (d19465 v h) (neg2 b411) (neg2 b61) b374 b375 (neg2 b508) b373

theorem d22205 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 539 ∨ ¬ v 102 ∨ v 374 ∨ ¬ v 137 ∨ ¬ v 69 ∨ v 379 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b540 : ¬ v 540 := u1x0 (d22074 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b61 : ¬ v 61 := u5x0 (d9983 v h) b379 b35 b522 b521
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b1 : ¬ v 1 := u6x4 (d11017 v h) (neg2 b137) (neg2 b375) (neg2 b69) (neg2 b365) (neg2 b15)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d22206 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 39 ∨ v 292 ∨ v 35 ∨ ¬ v 102 ∨ v 197 ∨ ¬ v 2 ∨ ¬ v 173 ∨ v 18 ∨ v 289 ∨ v 79 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b559 : ¬ v 559 := u3x0 h.g33.c2877 (neg2 b377) b43
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b198 : v 198 := u5x1 (d18905 v h) b43 b197 b199 b79
  have b89 : v 89 := u5x1 (d18883 v h) (neg2 b287) b291 b292 b289
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b560 : v 560 := u5x4 (d10174 v h) b48 (neg2 b365) (neg2 b89) b559
  have b44 : ¬ v 44 := u3x1 (d18680 v h) (neg2 b47) (neg2 b39)
  exact u2x2 (d18703 v h) (neg2 b560) b44

theorem d22207 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b349 : ¬ v 349 := u1x0 (d22072 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b539 : ¬ v 539 := u5x4 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413
  have b35 : ¬ v 35 := u3x0 (d22204 v h) (neg2 b445) b444
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b5 : v 5 := u9x0 (d22205 v h) b35 b539 (neg2 b102) b374 (neg2 b137) (neg2 b69) b379 (neg2 b287)
  have b508 : ¬ v 508 := u14x0 (d22206 v h) (neg2 b5) (neg2 b15) (neg2 b39) b292 b35 (neg2 b102) b197 (neg2 b2) (neg2 b173) b18 b289 b79 (neg2 b287)
  have b21 : v 21 := u7x2 (d21232 v h) (neg2 b69) (neg2 b63) b507 b444 b508 (neg2 b173)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b351 : v 351 := u6x5 (d18915 v h) (neg2 b347) b352 (neg2 b84) b349 b9
  have b37 : v 37 := u6x0 (d10749 v h) (neg2 b63) (neg2 b102) b35 (neg2 b347) (neg2 b287)
  have b91 : ¬ v 91 := u3x1 h.g21.c1872 (neg2 b351) b9
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  exact u7x7 (d19573 v h) b98 (neg2 b21) b118 b25 (neg2 b29) b58 (neg2 b69)

theorem d22208 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 509 ∨ v 508 ∨ v 18 ∨ v 614 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b301 : ¬ v 301 := u1x0 (d22073 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b21 : v 21 := u7x2 (d21232 v h) (neg2 b69) (neg2 b63) b507 b444 b508 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u6x3 (d10353 v h) b445 b443 b444 (neg2 b509) (neg2 b173)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b303 : v 303 := u6x3 (d18920 v h) (neg2 b299) b304 b9 b301 (neg2 b84)
  have b91 : ¬ v 91 := u3x1 h.g17.c1500 (neg2 b303) b9
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d22209 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 18 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b69 : ¬ v 69 := u6x0 (d22208 v h) (neg2 b509) b508 b18 b614 b444
  have b571 : ¬ v 571 := u2x0 (d21872 v h) b69
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b619 : ¬ v 619 := u2x0 (d21898 v h) b69
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b37 : v 37 := u6x3 (d19698 v h) (neg2 b299) b586 b583 (neg2 b63) b614
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : ¬ v 8 := u3x1 (d18731 v h) (neg2 b37) (neg2 b10)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b52 : ¬ v 52 := u3x2 (d18672 v h) (neg2 b53) (neg2 b37)
  have b50 : ¬ v 50 := u4x2 h.g6.c542 (neg2 b34) (neg2 b37) (neg2 b53)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b34) (neg2 b37)
  have b3 : v 3 := u10x0 (d17338 v h) b60 b4 b50 (neg2 b68) (neg2 b323) b571 b543 b544 b572
  have b620 : ¬ v 620 := u2x0 (d18700 v h) b52
  have b592 : ¬ v 592 := u2x0 (d18707 v h) b52
  have b355 : v 355 := u11x5 (d18994 v h) (neg2 b281) b50 (neg2 b85) b619 b4 b620 b543 b544 b592 b591
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b83 : v 83 := u2x1 h.g21.c1901 (neg2 b355)
  exact u3x3 h.g7.c621 (neg2 b68) (neg2 b83) b49

theorem d22210 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 374 ∨ v 18 ∨ ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b508 : v 508 := u4x0 (d22209 v h) b18 b35 b444
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b52 : ¬ v 52 := u3x1 (d18673 v h) (neg2 b50) (neg2 b34)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b20 : v 20 := u4x2 (d18769 v h) b457 b458 (neg2 b378)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b275 : ¬ v 275 := u5x0 (d22169 v h) (neg2 b508) b33 (neg2 b323) (neg2 b379)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b576 : v 576 := u8x1 (d13446 v h) (neg2 b281) b444 b18 b443 b575 b19 (neg2 b93)
  have b26 : ¬ v 26 := u4x0 h.g5.c486 (neg2 b29) (neg2 b50) (neg2 b53)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  exact u3x3 h.g38.c3412 (neg2 b610) (neg2 b323) b25

theorem d22211 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 18 ∨ ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b508 : v 508 := u4x0 (d22209 v h) b18 b35 b444
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b69 : v 69 := u6x0 (d22210 v h) b374 b18 (neg2 b5) b35 b444
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b86 : ¬ v 86 := u2x1 (d21616 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b563 : ¬ v 563 := u3x0 h.g33.c2919 (neg2 b377) b51
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b203 : v 203 := u5x1 (d18906 v h) b51 b204 b202 b79
  have b90 : v 90 := u5x1 (d18818 v h) (neg2 b335) b339 b340 b337
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b564 : v 564 := u5x3 (d10182 v h) b56 (neg2 b317) (neg2 b90) b563
  have b52 : ¬ v 52 := u3x1 (d18645 v h) (neg2 b55) (neg2 b39)
  exact u2x2 (d18696 v h) (neg2 b564) b52

theorem d22212 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 374 ∨ v 61 ∨ ¬ v 508 ∨ v 18 ∨ v 614 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  exact u2x2 h.g26.c2344 (neg2 b454) b50

theorem d22213 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 50 ∨ ¬ v 281 ∨ ¬ v 68 ∨ ¬ v 275 ∨ v 612 ∨ v 35 ∨ ¬ v 335 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b52 : ¬ v 52 := u3x1 (d18673 v h) (neg2 b50) (neg2 b34)
  have b49 : ¬ v 49 := u4x2 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b50)
  have b564 : ¬ v 564 := u2x0 (d18696 v h) b52
  have b592 : ¬ v 592 := u2x0 (d18707 v h) b52
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b339 : v 339 := u5x2 (d18818 v h) (neg2 b335) b90 b340 b337
  exact u2x2 h.g20.c1781 (neg2 b339) b97

theorem d22214 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b508 : v 508 := u4x0 (d22209 v h) b18 b35 b444
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b374 : v 374 := u5x0 (d22211 v h) b18 (neg2 b5) b35 b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b69 : ¬ v 69 := u7x0 (d22212 v h) (neg2 b374) b61 (neg2 b508) b18 b614 b444
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b102 : ¬ v 102 := u8x0 (d22213 v h) (neg2 b50) (neg2 b281) (neg2 b68) (neg2 b275) b612 b35 (neg2 b335)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u3x0 (d21534 v h) b18 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b238 : ¬ v 238 := u2x0 h.g13.c1136 b55
  have b273 : ¬ v 273 := u2x0 h.g14.c1274 b55
  have b53 : v 53 := u5x0 (d18794 v h) b274 b272 b273 b81
  have b26 : ¬ v 26 := u4x0 h.g5.c486 (neg2 b29) (neg2 b50) (neg2 b53)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b27 : v 27 := u3x2 h.g35.c3117 (neg2 b582) (neg2 b335)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b554 : ¬ v 554 := u3x0 h.g32.c2823 (neg2 b359) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b87 : ¬ v 87 := u6x5 (d10157 v h) (neg2 b281) b26 b554 b552 b551
  have b34 : v 34 := u6x1 (d10221 v h) (neg2 b281) b586 (neg2 b95) b584 b583
  have b239 : ¬ v 239 := u2x0 h.g13.c1137 b101
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b52 : ¬ v 52 := u3x1 (d18673 v h) (neg2 b50) (neg2 b34)
  exact u4x4 (d18866 v h) b52 b238 b237 b239

theorem d22215 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 275 ∨ ¬ v 508 ∨ ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b18 : v 18 := u4x0 (d22214 v h) (neg2 b5) b35 b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  exact u5x5 (d10274 v h) (neg2 b275) b33 b614 b612 (neg2 b102)

theorem d22216 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 508 ∨ ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b18 : v 18 := u4x0 (d22214 v h) (neg2 b5) b35 b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b21 : v 21 := u6x0 (d22215 v h) (neg2 b275) (neg2 b508) (neg2 b5) b35 b444
  have b68 : ¬ v 68 := u6x3 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b20) b444 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b33 : v 33 := u6x5 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b576 : v 576 := u6x1 (d12004 v h) (neg2 b275) b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  exact u10x10 (d17598 v h) (neg2 b379) (neg2 b18) b394 b386 b398 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d22217 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : v 18 := u4x0 (d22214 v h) (neg2 b5) b35 b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b583 : ¬ v 583 := u2x0 (d21917 v h) (neg2 b18)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b275 : ¬ v 275 := u5x0 (d22216 v h) (neg2 b508) (neg2 b5) b35 b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b37 : ¬ v 37 := u3x1 (d18672 v h) (neg2 b53) (neg2 b52)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b281 : ¬ v 281 := u7x5 (d16054 v h) b37 b614 b586 (neg2 b63) b34 b583
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b6 : ¬ v 6 := u15x14 (d20214 v h) (neg2 b102) b614 b33 (neg2 b20) b59 b60 b548 b576 b612 (neg2 b2) (neg2 b58) b444 (neg2 b5) (neg2 b18)
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d22218 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : v 18 := u4x0 (d22214 v h) (neg2 b5) b35 b444
  have b583 : ¬ v 583 := u2x0 (d21917 v h) (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u4x0 (d22217 v h) (neg2 b5) b35 b444
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b21 : v 21 := u6x3 (d20219 v h) (neg2 b63) b508 b19 (neg2 b58) b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b37 : v 37 := u6x3 (d19698 v h) (neg2 b299) b586 b583 (neg2 b63) b614
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b20 : ¬ v 20 := u3x2 (d18667 v h) (neg2 b37) (neg2 b21)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b52 : ¬ v 52 := u3x2 (d18672 v h) (neg2 b53) (neg2 b37)
  exact u2x2 h.g27.c2355 (neg2 b458) b52

theorem d22219 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : ¬ v 5 := u3x0 (d22218 v h) b35 b444
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b18 : v 18 := u4x1 (d22209 v h) b508 b35 b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : ¬ v 379 := u5x4 (d10590 v h) b9 b375 b373 (neg2 b299)
  exact u2x2 h.g29.c2528 b379 (neg2 b58)

theorem d22220 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 18 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b540 : ¬ v 540 := u1x0 (d22074 v h) 
  have b508 : v 508 := u3x0 (d22219 v h) b35 b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : ¬ v 5 := u3x0 (d22218 v h) b35 b444
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b68 : ¬ v 68 := u6x3 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b20) b444 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b33 : v 33 := u6x5 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b1 : v 1 := u5x2 (d8416 v h) (neg2 b275) b542 b540 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d22221 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : ¬ v 5 := u3x0 (d22218 v h) b35 b444
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b508 : v 508 := u3x0 (d22219 v h) b35 b444
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b21 : ¬ v 21 := u4x0 (d22220 v h) (neg2 b18) b35 b444
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b52 : ¬ v 52 := u3x1 (d18670 v h) (neg2 b49) (neg2 b33)
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  exact u2x2 h.g25.c2229 (neg2 b426) b52

theorem d22222 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b5 : ¬ v 5 := u3x0 (d22218 v h) b35 b444
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b508 : v 508 := u3x0 (d22219 v h) b35 b444
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b18 : ¬ v 18 := u3x0 (d22221 v h) b35 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b69 : ¬ v 69 := u7x0 (d22212 v h) (neg2 b374) b61 (neg2 b508) b18 b614 b444
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b102 : ¬ v 102 := u8x0 (d22213 v h) (neg2 b50) (neg2 b281) (neg2 b68) (neg2 b275) b612 b35 (neg2 b335)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b273 : ¬ v 273 := u2x0 h.g14.c1274 b55
  have b53 : v 53 := u5x0 (d18794 v h) b274 b272 b273 b81
  have b26 : ¬ v 26 := u4x0 h.g5.c486 (neg2 b29) (neg2 b50) (neg2 b53)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b27 : v 27 := u3x2 h.g35.c3117 (neg2 b582) (neg2 b335)
  have b25 : v 25 := u8x2 (d21468 v h) (neg2 b27) b5 (neg2 b29) b580 b608 b207 (neg2 b58)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d22223 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 374 ∨ ¬ v 413 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 94 ∨ ¬ v 3 ∨ ¬ v 275 ∨ v 426 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : ¬ v 44 := u3x1 (d18669 v h) (neg2 b43) (neg2 b35)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b323 : ¬ v 323 := u5x3 (d22169 v h) (neg2 b275) (neg2 b508) b33 (neg2 b379)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b27 : ¬ v 27 := u8x1 (d15198 v h) b323 b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d22224 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 90 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 374 ∨ ¬ v 413 ∨ ¬ v 78 ∨ v 579 ∨ ¬ v 94 ∨ ¬ v 275 ∨ v 580 ∨ ¬ v 335 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b25 : v 25 := u5x0 (d10483 v h) (neg2 b275) b582 (neg2 b94) b580
  have b26 : v 26 := u6x1 (d10213 v h) (neg2 b281) b582 b579 (neg2 b94) b580
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b53 : ¬ v 53 := u4x3 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  exact u5x5 (d18818 v h) (neg2 b335) b90 b339 b340 b337

theorem d22225 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 34 ∨ v 411 ∨ v 583 ∨ ¬ v 86 ∨ ¬ v 68 ∨ v 614 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b586 : v 586 := u7x2 (d16054 v h) b37 b614 (neg2 b63) b34 (neg2 b281) b583
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b550 : v 550 := u10x1 (d17450 v h) b18 b547 b411 b138 b443 (neg2 b86) b548 b445 b444
  have b19 : v 19 := u8x0 (d15295 v h) b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d22226 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 275 ∨ v 614 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b2 : v 2 := u3x0 (d22143 v h) (neg2 b86) b60
  have b136 : v 136 := u3x0 (d21534 v h) b18 (neg2 b86)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b374 : v 374 := u4x1 (d10298 v h) (neg2 b78) b375 b373
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b5 : v 5 := u14x0 (d22223 v h) (neg2 b374) (neg2 b413) b579 (neg2 b379) (neg2 b377) (neg2 b378) b59 (neg2 b94) (neg2 b3) (neg2 b275) b426 (neg2 b508) b444
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b27 : ¬ v 27 := u10x0 (d22225 v h) b34 b411 b583 (neg2 b86) (neg2 b68) b614 b18 (neg2 b508) b444
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b25 : v 25 := u5x0 (d10483 v h) (neg2 b275) b582 (neg2 b94) b580
  have b26 : v 26 := u6x1 (d10213 v h) (neg2 b281) b582 b579 (neg2 b94) b580
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b53 : ¬ v 53 := u4x3 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b90 : v 90 := u12x1 (d22224 v h) b27 (neg2 b50) (neg2 b5) (neg2 b374) (neg2 b413) (neg2 b78) b579 (neg2 b94) (neg2 b275) b580 (neg2 b335)
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  exact u4x4 (d10465 v h) b49 (neg2 b275) (neg2 b90) b564

theorem d22227 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 3 ∨ v 426 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b44 : ¬ v 44 := u7x1 (d22016 v h) (neg2 b35) (neg2 b3) b422 (neg2 b33) b60 (neg2 b377)
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d22228 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 3 ∨ v 614 ∨ v 18 ∨ v 612 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b58 : ¬ v 58 := u5x0 (d22227 v h) (neg2 b33) (neg2 b3) b426 b444
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d22229 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 614 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b243 : ¬ v 243 := u6x0 (d22226 v h) (neg2 b275) b614 b18 (neg2 b508) b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b58 : ¬ v 58 := u5x0 (d22227 v h) (neg2 b33) (neg2 b3) b426 b444
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b279 : ¬ v 279 := u2x0 (d21850 v h) b68
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b377 : ¬ v 377 := u8x0 (d22228 v h) (neg2 b33) (neg2 b102) (neg2 b3) b614 b18 b612 b444
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b280 : v 280 := u7x5 (d19115 v h) (neg2 b275) b277 (neg2 b2) (neg2 b69) b279 (neg2 b137)
  exact u3x3 h.g15.c1330 (neg2 b280) (neg2 b101) b25

theorem d22230 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 374 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b411 : ¬ v 411 := u6x0 (d19465 v h) (neg2 b61) b374 b375 (neg2 b508) b373
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u5x5 (d10348 v h) b23 (neg2 b359) b445 b443 b444

theorem d22231 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 243 ∨ ¬ v 377 ∨ v 374 ∨ v 614 ∨ v 18 ∨ v 612 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b475 : ¬ v 475 := u1x0 (d21783 v h) 
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b33 : ¬ v 33 := u8x1 (d22228 v h) (neg2 b377) (neg2 b102) (neg2 b3) b614 b18 b612 b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b346 : ¬ v 346 := u4x0 (d19218 v h) b208 b207 (neg2 b69)
  have b298 : ¬ v 298 := u4x0 (d19217 v h) b208 b207 (neg2 b69)
  have b20 : ¬ v 20 := u4x2 (d19714 v h) b33 b18 (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b94 : ¬ v 94 := u11x1 (d13829 v h) b378 b7 b243 b8 b252 b217 (neg2 b2) (neg2 b5) (neg2 b6) (neg2 b69)
  exact u12x12 (d19843 v h) (neg2 b84) b7 b8 b94 (neg2 b6) b297 b345 b217 b298 b346 b475 (neg2 b5)

theorem d22232 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 377 ∨ v 393 ∨ v 385 ∨ v 374 ∨ v 614 ∨ v 18 ∨ v 612 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b58 : v 58 := u8x0 (d22231 v h) b243 (neg2 b377) b374 b614 b18 b612 b444
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b50 : ¬ v 50 := u3x0 (d18673 v h) (neg2 b52) (neg2 b34)
  exact u2x2 h.g23.c2081 (neg2 b386) b50

theorem d22233 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b275 : ¬ v 275 := u5x0 (d22229 v h) b614 b18 (neg2 b508) b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b377 : v 377 := u5x0 (d22230 v h) b374 b18 (neg2 b508) b444
  have b243 : v 243 := u9x0 (d22232 v h) (neg2 b377) b393 b385 b374 b614 b18 b612 b444
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b136 : v 136 := u3x0 (d21534 v h) b18 (neg2 b86)
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  exact u5x5 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136) (neg2 b375)

theorem d22234 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 374 ∨ v 414 ∨ v 18 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b136 : v 136 := u3x0 (d21534 v h) b18 (neg2 b86)
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  exact u5x5 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136) (neg2 b375)

theorem d22235 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 374 ∨ ¬ v 614 ∨ v 18 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b173 : v 173 := u5x0 (d22234 v h) b374 b414 b18 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b576 : v 576 := u8x1 (d13446 v h) (neg2 b281) b444 b18 b443 b575 b19 (neg2 b93)
  exact u2x2 (d18705 v h) (neg2 b576) b20

theorem d22236 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 286 ∨ v 283 ∨ ¬ v 137 ∨ ¬ v 3 ∨ ¬ v 69 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : v 4 := u6x2 (d18804 v h) (neg2 b281) b283 (neg2 b85) b286 b285
  have b89 : v 89 := u5x1 (d18857 v h) (neg2 b281) b283 b285 b286
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  exact u4x4 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d22237 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b614 : v 614 := u4x0 (d22233 v h) b18 (neg2 b508) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b377 : v 377 := u5x0 (d22230 v h) b374 b18 (neg2 b508) b444
  have b173 : v 173 := u5x0 (d22234 v h) b374 b414 b18 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b58 : ¬ v 58 := u5x0 (d22235 v h) b374 (neg2 b614) b18 b444
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u7x0 (d22236 v h) b286 b283 (neg2 b137) (neg2 b3) (neg2 b69) b285
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b94 : ¬ v 94 := u11x1 (d13829 v h) b378 b7 b243 b8 b252 b217 (neg2 b2) (neg2 b5) (neg2 b6) (neg2 b69)
  exact u7x7 (d19850 v h) (neg2 b5) b217 b8 b7 b94 b212 (neg2 b6)

theorem d22238 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 82 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b540 : ¬ v 540 := u1x0 (d22074 v h) 
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b323 : ¬ v 323 := u4x2 (d16972 v h) (neg2 b275) (neg2 b508) (neg2 b69)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b614 : v 614 := u4x0 (d22233 v h) b18 (neg2 b508) b444
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b43 : ¬ v 43 := u3x0 (d18669 v h) (neg2 b44) (neg2 b35)
  have b33 : ¬ v 33 := u7x4 (d22016 v h) (neg2 b35) (neg2 b44) (neg2 b3) b422 b60 (neg2 b377)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b21 : ¬ v 21 := u4x1 (d19384 v h) b33 b18 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b15 : ¬ v 15 := u9x0 (d15112 v h) (neg2 b382) (neg2 b24) (neg2 b5) (neg2 b6) b444 b576 b18 (neg2 b69)
  exact u7x7 (d12670 v h) (neg2 b365) b540 (neg2 b382) b15 b59 b1 (neg2 b84)

theorem d22239 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b540 : ¬ v 540 := u1x0 (d22074 v h) 
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b539 : ¬ v 539 := u2x0 h.g30.c2668 (neg2 b82)
  have b5 : ¬ v 5 := u6x0 (d22238 v h) (neg2 b82) (neg2 b69) b18 (neg2 b508) b444
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b1 : v 1 := u5x2 (d8416 v h) (neg2 b275) b542 b540 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d22240 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b279 : ¬ v 279 := u2x0 (d21850 v h) b68
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b82 : ¬ v 82 := u5x0 (d22239 v h) (neg2 b69) b18 (neg2 b508) b444
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b280 : v 280 := u7x5 (d19115 v h) (neg2 b275) b277 (neg2 b2) (neg2 b69) b279 (neg2 b137)
  have b286 : v 286 := u7x1 (d22236 v h) (neg2 b281) b283 (neg2 b137) (neg2 b3) (neg2 b69) b285
  have b33 : v 33 := u3x2 h.g15.c1331 (neg2 b280) (neg2 b102)
  have b25 : v 25 := u3x2 h.g15.c1330 (neg2 b280) (neg2 b101)
  have b26 : v 26 := u3x2 h.g15.c1375 (neg2 b286) (neg2 b101)
  have b34 : v 34 := u3x2 h.g15.c1376 (neg2 b286) (neg2 b102)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d22241 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : v 58 := u4x0 (d22240 v h) b18 (neg2 b508) b444
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b279 : ¬ v 279 := u2x1 (d21827 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b82 : ¬ v 82 := u5x0 (d22239 v h) (neg2 b69) b18 (neg2 b508) b444
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b280 : v 280 := u7x5 (d19115 v h) (neg2 b275) b277 (neg2 b2) (neg2 b69) b279 (neg2 b137)
  exact u3x3 h.g15.c1331 (neg2 b280) (neg2 b102) b33

theorem d22244 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 96 ∨ ¬ v 68 ∨ v 587 ∨ ¬ v 614 ∨ v 18 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b44 : ¬ v 44 := u3x1 (d18669 v h) (neg2 b43) (neg2 b35)
  have b588 : ¬ v 588 := u2x0 (d18701 v h) b44
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b48 : v 48 := u5x0 (d10229 v h) (neg2 b365) (neg2 b96) b587 b588
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b19 : ¬ v 19 := u4x0 h.g4.c382 (neg2 b24) (neg2 b43) (neg2 b48)
  have b20 : ¬ v 20 := u3x2 (d18674 v h) (neg2 b39) (neg2 b23)
  exact u6x6 (d22023 v h) b20 b19 b445 b18 b60 (neg2 b68)

theorem d22245 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u4x0 (d22241 v h) b18 (neg2 b508) b444
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u4x0 (d22240 v h) b18 (neg2 b508) b444
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b323 : ¬ v 323 := u5x3 (d22169 v h) (neg2 b275) (neg2 b508) b33 (neg2 b379)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b614 : v 614 := u4x0 (d22233 v h) b18 (neg2 b508) b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b43 : ¬ v 43 := u7x0 (d22244 v h) (neg2 b96) (neg2 b68) b587 (neg2 b614) b18 b444
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b588 : v 588 := u5x4 (d10227 v h) b43 (neg2 b335) (neg2 b96) b587
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b65 : v 65 := u2x1 h.g36.c3179 (neg2 b588)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b47 : ¬ v 47 := u4x3 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  exact u5x5 (d9724 v h) b59 (neg2 b381) b406 b405 b13

theorem d22246 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 89 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b58 : v 58 := u4x0 (d22240 v h) b18 (neg2 b508) b444
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b323 : ¬ v 323 := u5x3 (d22169 v h) (neg2 b275) (neg2 b508) b33 (neg2 b379)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b560 : v 560 := u5x4 (d10171 v h) b43 (neg2 b335) (neg2 b89) b559
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b64 : v 64 := u2x1 h.g33.c2882 (neg2 b560)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g5.c471 (neg2 b29) (neg2 b30) (neg2 b45)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d22247 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u4x0 (d22241 v h) b18 (neg2 b508) b444
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u4x0 (d22240 v h) b18 (neg2 b508) b444
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b323 : ¬ v 323 := u5x3 (d22169 v h) (neg2 b275) (neg2 b508) b33 (neg2 b379)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b614 : v 614 := u4x0 (d22233 v h) b18 (neg2 b508) b444
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b43 : v 43 := u5x0 (d22246 v h) (neg2 b89) b18 (neg2 b508) b444
  have b44 : ¬ v 44 := u3x1 (d18669 v h) (neg2 b43) (neg2 b35)
  have b560 : ¬ v 560 := u2x0 (d18703 v h) b44
  have b48 : v 48 := u5x0 (d10174 v h) (neg2 b365) (neg2 b89) b559 b560
  have b21 : ¬ v 21 := u4x0 h.g4.c389 (neg2 b24) (neg2 b45) (neg2 b48)
  have b19 : ¬ v 19 := u4x0 h.g4.c382 (neg2 b24) (neg2 b43) (neg2 b48)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u8x8 (d20805 v h) (neg2 b281) b548 b576 b19 b18 (neg2 b68) b444 b443

theorem d22248 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b58 : v 58 := u4x0 (d22240 v h) b18 (neg2 b508) b444
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b323 : ¬ v 323 := u5x3 (d22169 v h) (neg2 b275) (neg2 b508) b33 (neg2 b379)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b614 : v 614 := u4x0 (d22233 v h) b18 (neg2 b508) b444
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b5 : v 5 := u14x0 (d22223 v h) (neg2 b374) (neg2 b413) b579 (neg2 b379) (neg2 b377) (neg2 b378) b59 (neg2 b94) (neg2 b3) (neg2 b275) b426 (neg2 b508) b444
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b37 : ¬ v 37 := u3x1 (d18688 v h) (neg2 b44) (neg2 b45)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b586 : v 586 := u5x2 (d10484 v h) (neg2 b275) b33 (neg2 b95) b584
  exact u8x8 (d22190 v h) (neg2 b586) b556 (neg2 b614) b81 b33 (neg2 b35) (neg2 b5) (neg2 b275)

theorem d22249 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b374 : v 374 := u4x0 (d22237 v h) b18 (neg2 b508) b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b58 : v 58 := u4x0 (d22240 v h) b18 (neg2 b508) b444
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b323 : ¬ v 323 := u5x3 (d22169 v h) (neg2 b275) (neg2 b508) b33 (neg2 b379)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b69 : ¬ v 69 := u4x0 (d22241 v h) b18 (neg2 b508) b444
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b96 : ¬ v 96 := u4x0 (d22245 v h) b18 (neg2 b508) b444
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b89 : ¬ v 89 := u4x0 (d22247 v h) b18 (neg2 b508) b444
  have b243 : ¬ v 243 := u4x0 (d22248 v h) b18 (neg2 b508) b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b277 : v 277 := u5x2 (d18882 v h) b89 (neg2 b275) b279 b280
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b1 : v 1 := u3x2 h.g15.c1306 (neg2 b277) (neg2 b58)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b41) (neg2 b45)
  have b136 : ¬ v 136 := u3x0 h.g8.c758 (neg2 b82) b42
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u8x6 (d14573 v h) b4 b411 b18 b544 b444 (neg2 b85) b60
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d22250 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 275 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : v 18 := u3x0 (d22249 v h) (neg2 b508) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b33 : v 33 := u5x2 (d22169 v h) (neg2 b275) (neg2 b508) (neg2 b323) (neg2 b379)
  exact u3x3 (d18721 v h) (neg2 b33) (neg2 b17) (neg2 b20)

theorem d22251 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 17 ∨ v 60 ∨ ¬ v 20 ∨ ¬ v 378 ∨ ¬ v 58 ∨ v 8 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u9x3 (d18380 v h) b329 (neg2 b17) b8 b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  exact u7x7 (d18327 v h) b329 (neg2 b17) b60 b8 b3 (neg2 b20) (neg2 b378)

theorem d22252 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 45 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b18 : v 18 := u3x0 (d22249 v h) (neg2 b508) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b323 : ¬ v 323 := u4x0 (d22250 v h) (neg2 b275) (neg2 b508) b444
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b43 : ¬ v 43 := u3x0 (d18669 v h) (neg2 b44) (neg2 b35)
  have b37 : ¬ v 37 := u3x1 (d18688 v h) (neg2 b44) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b329 : v 329 := u8x0 (d22251 v h) (neg2 b17) b60 (neg2 b20) (neg2 b378) (neg2 b58) b8 b81
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d22253 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : v 18 := u3x0 (d22249 v h) (neg2 b508) b444
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 (d21917 v h) (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b37 : ¬ v 37 := u3x1 (d18672 v h) (neg2 b53) (neg2 b52)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b281 : ¬ v 281 := u7x5 (d16054 v h) b37 b614 b586 (neg2 b63) b34 b583
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b102 : ¬ v 102 := u15x0 (d20214 v h) b614 b33 (neg2 b20) b59 b60 b548 b576 b612 (neg2 b2) (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  have b88 : v 88 := u10x0 (d21460 v h) b102 (neg2 b3) (neg2 b6) (neg2 b5) b257 b81 (neg2 b17) (neg2 b2) (neg2 b18)
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  exact u6x6 (d10165 v h) b39 (neg2 b311) b558 b556 b555 (neg2 b88)

theorem d22254 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : v 18 := u3x0 (d22249 v h) (neg2 b508) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b275 : v 275 := u3x0 (d22253 v h) (neg2 b508) b444
  have b323 : ¬ v 323 := u4x0 (d22250 v h) (neg2 b275) (neg2 b508) b444
  have b45 : ¬ v 45 := u4x1 (d22252 v h) (neg2 b275) (neg2 b508) b444
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397 b398

theorem d22255 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 45 ∨ v 394 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d22256 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 18 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b20 : ¬ v 20 := u7x0 (d22255 v h) (neg2 b21) (neg2 b45) b394 (neg2 b378) (neg2 b2) (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b24 : ¬ v 24 := u7x0 (d22012 v h) b410 (neg2 b45) (neg2 b2) (neg2 b18) (neg2 b68) (neg2 b21)
  have b22 : ¬ v 22 := u7x0 (d22014 v h) b402 (neg2 b45) (neg2 b2) (neg2 b18) (neg2 b68) (neg2 b21)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d22257 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 18 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b323 : v 323 := u3x0 (d22256 v h) (neg2 b18) b444
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b8 : ¬ v 8 := u5x2 (d19910 v h) (neg2 b275) (neg2 b323) b508 b60
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b426 : v 426 := u5x3 (d22227 v h) (neg2 b58) (neg2 b33) (neg2 b3) b444
  have b281 : v 281 := u8x0 (d19298 v h) (neg2 b3) b60 (neg2 b378) (neg2 b35) (neg2 b33) b8 (neg2 b377)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d22258 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b275 : ¬ v 275 := u3x0 (d22257 v h) (neg2 b18) b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b21 : v 21 := u6x3 (d20219 v h) (neg2 b63) b508 b19 (neg2 b58) b444
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b20 : ¬ v 20 := u4x0 h.g4.c411 (neg2 b21) (neg2 b52) (neg2 b53)
  exact u5x5 (d21503 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)

theorem d22259 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 509 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b173 : v 173 := u5x0 (d22234 v h) b374 b414 b18 b60
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b614 : ¬ v 614 := u5x2 (d22235 v h) (neg2 b58) b374 b18 b444
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b69 : ¬ v 69 := u6x0 (d22208 v h) (neg2 b509) b508 b18 b614 b444
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b4 : ¬ v 4 := u4x0 h.g3.c290 (neg2 b10) (neg2 b50) (neg2 b53)
  have b26 : ¬ v 26 := u4x0 h.g5.c486 (neg2 b29) (neg2 b50) (neg2 b53)
  have b286 : v 286 := u6x4 (d18804 v h) (neg2 b281) b283 b4 (neg2 b85) b285
  exact u3x3 h.g15.c1375 (neg2 b286) (neg2 b101) b26

theorem d22260 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 378 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b173 : v 173 := u5x0 (d22234 v h) b374 b414 b18 b60
  have b58 : ¬ v 58 := u3x0 (d22259 v h) (neg2 b509) b444
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b21 : v 21 := u7x2 (d21232 v h) (neg2 b69) (neg2 b63) b507 b444 b508 (neg2 b173)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  exact u3x3 h.g29.c2562 (neg2 b509) (neg2 b281) b34

theorem d22261 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 378 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b509 : ¬ v 509 := u3x0 (d22260 v h) (neg2 b378) b444
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  have b413 : v 413 := u4x1 (d18830 v h) b414 b411 b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b4 : v 4 := u8x1 (d20942 v h) (neg2 b413) (neg2 b85) b6 b544 b444 b543 b443
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b374 : ¬ v 374 := u5x1 (d15476 v h) (neg2 b305) (neg2 b413) (neg2 b2) (neg2 b4)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b283 : v 283 := u7x2 (d22236 v h) (neg2 b281) b286 (neg2 b137) (neg2 b3) (neg2 b69) b285
  exact u2x2 h.g15.c1349 (neg2 b283) b82

theorem d22262 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 378 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b509 : ¬ v 509 := u3x0 (d22260 v h) (neg2 b378) b444
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b58 : v 58 := u3x0 (d22261 v h) (neg2 b378) b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b69 : ¬ v 69 := u4x3 (d19384 v h) b33 (neg2 b21) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b19 : ¬ v 19 := u4x0 h.g4.c351 (neg2 b21) (neg2 b35) (neg2 b37)
  have b20 : ¬ v 20 := u3x2 (d18667 v h) (neg2 b37) (neg2 b21)
  exact u6x6 (d22023 v h) b20 b19 b445 b18 b60 (neg2 b68)

theorem d22263 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b509 : ¬ v 509 := u3x0 (d22260 v h) (neg2 b378) b444
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b614 : ¬ v 614 := u8x0 (d17424 v h) b445 (neg2 b21) b509 b443 b507 b444 b508
  have b58 : v 58 := u3x0 (d22261 v h) (neg2 b378) b444
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b33 : ¬ v 33 := u5x1 (d22227 v h) (neg2 b58) (neg2 b3) b426 b444
  have b37 : ¬ v 37 := u3x0 (d22262 v h) (neg2 b378) b444
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d22266 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b378 : ¬ v 378 := u2x0 (d22263 v h) b444
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b21 : v 21 := u7x2 (d21232 v h) (neg2 b69) (neg2 b63) b507 b444 b508 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : v 26 := u8x3 (d19130 v h) (neg2 b21) b78 b148 b153 b99 (neg2 b29) b18
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  exact u5x5 (d18849 v h) b78 b157 b158 b34 b159

theorem d22267 (v : Nat → Prop) (h : Inputs v) : v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected z
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b445 : ¬ v 445 := u2x0 (d22207 v h) b444
  have b35 : v 35 := u2x0 (d22222 v h) b444
  have b508 : ¬ v 508 := u2x0 (d22254 v h) b444
  have b18 : ¬ v 18 := u2x0 (d22258 v h) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b378 : ¬ v 378 := u2x0 (d22263 v h) b444
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b21 : v 21 := u7x2 (d21232 v h) (neg2 b69) (neg2 b63) b507 b444 b508 (neg2 b173)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b411 : ¬ v 411 := u2x0 (d22266 v h) b444
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b286 : v 286 := u7x1 (d22236 v h) (neg2 b281) b283 (neg2 b137) (neg2 b3) (neg2 b69) b285
  exact u3x3 h.g15.c1376 (neg2 b286) (neg2 b102) b34

theorem d22268 (v : Nat → Prop) (h : Inputs v) : v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected z
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d22269 (v : Nat → Prop) (h : Inputs v) : v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected z
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u2x2 (d18691 v h) b20 (neg2 b444)

theorem d22270 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u2x2 h.g26.c2300 (neg2 b444) (neg2 b79)

theorem d22271 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u2x2 (d17534 v h) (neg2 b576) (neg2 b444)

theorem d22272 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u2x2 (d17491 v h) (neg2 b548) (neg2 b444)

theorem d22273 (v : Nat → Prop) (h : Inputs v) : v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected z
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d22274 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  exact u4x4 (d17722 v h) (neg2 b65) (neg2 b29) (neg2 b444) (neg2 b21)

theorem d22275 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  exact u4x4 (d19383 v h) (neg2 b64) (neg2 b21) (neg2 b29) (neg2 b444)

theorem d22276 (v : Nat → Prop) (h : Inputs v) : v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected z
  have b61 : v 61 := u1x0 (d22268 v h) 
  exact u2x2 (d18714 v h) b27 (neg2 b61)

theorem d22279 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected z)
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  exact u3x3 (d18667 v h) (neg2 b37) (neg2 b21) (neg2 b20)

theorem d22281 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 := by
  apply Classical.byContradiction
  intro rejected
  have b620 : v 620 := Classical.byContradiction (fun z => rejected z)
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  exact u4x4 (d19754 v h) (neg2 b620) (neg2 b63) (neg2 b20) (neg2 b21)

theorem d22282 (v : Nat → Prop) (h : Inputs v) : v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : ¬ v 381 := fun z => rejected z
  have b65 : ¬ v 65 := u1x0 (d22274 v h) 
  exact u2x2 h.g33.c2950 b381 b65

theorem d22283 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 := by
  apply Classical.byContradiction
  intro rejected
  have b572 : v 572 := Classical.byContradiction (fun z => rejected z)
  have b65 : ¬ v 65 := u1x0 (d22274 v h) 
  exact u2x2 h.g34.c3015 (neg2 b572) b65

theorem d22284 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected z)
  have b65 : ¬ v 65 := u1x0 (d22274 v h) 
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d22285 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 := by
  apply Classical.byContradiction
  intro rejected
  have b584 : v 584 := Classical.byContradiction (fun z => rejected z)
  have b65 : ¬ v 65 := u1x0 (d22274 v h) 
  exact u2x2 h.g36.c3138 (neg2 b584) b65

theorem d22287 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 := by
  apply Classical.byContradiction
  intro rejected
  have b592 : v 592 := Classical.byContradiction (fun z => rejected z)
  have b65 : ¬ v 65 := u1x0 (d22274 v h) 
  exact u2x2 h.g36.c3221 (neg2 b592) b65

theorem d22288 (v : Nat → Prop) (h : Inputs v) : v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : ¬ v 380 := fun z => rejected z
  have b64 : ¬ v 64 := u1x0 (d22275 v h) 
  exact u2x2 h.g30.c2653 b380 b64

theorem d22289 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected z)
  have b64 : ¬ v 64 := u1x0 (d22275 v h) 
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d22293 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 := by
  apply Classical.byContradiction
  intro rejected
  have b564 : v 564 := Classical.byContradiction (fun z => rejected z)
  have b64 : ¬ v 64 := u1x0 (d22275 v h) 
  exact u2x2 h.g33.c2924 (neg2 b564) b64

theorem d22294 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected z)
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  exact u4x4 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d22295 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected z)
  have b37 : ¬ v 37 := u1x0 (d22279 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d22298 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ ¬ v 26 ∨ ¬ v 35 ∨ v 60 ∨ v 6 ∨ v 34 ∨ ¬ v 413 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b18 : ¬ v 18 := u4x3 (d19060 v h) (neg2 b26) (neg2 b63) (neg2 b444)
  have b138 : ¬ v 138 := u3x2 (d10450 v h) (neg2 b444) (neg2 b413)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b99 : v 99 := u10x8 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b78 b92 b148 b18 (neg2 b29) (neg2 b20)
  have b286 : v 286 := u7x1 (d22236 v h) (neg2 b281) b283 (neg2 b137) (neg2 b3) (neg2 b69) b285
  have b102 : ¬ v 102 := u3x1 h.g15.c1376 (neg2 b286) b34
  have b4 : v 4 := u3x2 h.g15.c1373 (neg2 b286) (neg2 b99)
  have b10 : v 10 := u8x5 (d19712 v h) (neg2 b4) b9 b102 b247 b81 (neg2 b2) b252
  exact u4x4 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d22299 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 35 ∨ v 60 ∨ v 6 ∨ v 34 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b548 : ¬ v 548 := u1x0 (d22272 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b138 : ¬ v 138 := u3x2 (d10450 v h) (neg2 b444) (neg2 b413)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b18 : ¬ v 18 := u4x3 (d19060 v h) (neg2 b26) (neg2 b63) (neg2 b444)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b377 : v 377 := u8x0 (d22298 v h) (neg2 b26) (neg2 b35) b60 b6 b34 (neg2 b413) (neg2 b3)
  have b44 : ¬ v 44 := u7x1 (d22016 v h) (neg2 b35) (neg2 b3) b422 (neg2 b33) b60 (neg2 b377)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b378 : ¬ v 378 := u4x2 (d18768 v h) b425 b426 b8
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b99 : v 99 := u10x8 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b78 b92 b148 b18 (neg2 b29) (neg2 b20)
  have b286 : v 286 := u7x1 (d22236 v h) (neg2 b281) b283 (neg2 b137) (neg2 b3) (neg2 b69) b285
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b102 : ¬ v 102 := u3x1 h.g15.c1376 (neg2 b286) b34
  have b4 : v 4 := u3x2 h.g15.c1373 (neg2 b286) (neg2 b99)
  have b10 : v 10 := u8x5 (d19712 v h) (neg2 b4) b9 b102 b247 b81 (neg2 b2) b252
  exact u4x4 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d22300 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 377 ∨ ¬ v 35 ∨ v 411 ∨ v 60 ∨ v 6 ∨ v 34 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b544 : ¬ v 544 := u1x0 (d22289 v h) 
  have b580 : ¬ v 580 := u1x0 (d22284 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b79 : ¬ v 79 := u1x0 (d22270 v h) 
  have b599 : ¬ v 599 := u3x0 h.g37.c3307 (neg2 b377) b6
  have b26 : ¬ v 26 := u8x0 (d22299 v h) (neg2 b35) b60 b6 b34 (neg2 b413) (neg2 b3) (neg2 b33)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b138 : ¬ v 138 := u3x2 (d10450 v h) (neg2 b444) (neg2 b413)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b600 : ¬ v 600 := u2x0 (d18699 v h) b8
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b207 : ¬ v 207 := u3x1 (d18719 v h) (neg2 b413) (neg2 b137)
  have b92 : ¬ v 92 := u3x0 (d21545 v h) b6 (neg2 b137)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b208 : v 208 := u8x0 (d21188 v h) b78 b92 b34 (neg2 b35) b26 (neg2 b61) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b44 : ¬ v 44 := u7x1 (d22016 v h) (neg2 b35) (neg2 b3) b422 (neg2 b33) b60 (neg2 b377)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b378 : ¬ v 378 := u4x2 (d18768 v h) b425 b426 b8
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b41 : ¬ v 41 := u4x2 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b43)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b98 : v 98 := u7x0 (d19573 v h) (neg2 b21) b118 b25 (neg2 b29) b58 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u12x6 (d14900 v h) b26 (neg2 b94) b411 b576 b580 (neg2 b29) b544 (neg2 b21) b579 b18 (neg2 b69)
  have b317 : ¬ v 317 := u4x1 (d18885 v h) b89 b319 b321
  have b99 : v 99 := u10x8 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b78 b92 b148 b18 (neg2 b29) (neg2 b20)
  have b13 : v 13 := u5x1 (d19561 v h) (neg2 b98) b79 (neg2 b35) (neg2 b84)
  have b602 : v 602 := u5x1 (d10247 v h) b317 b600 (neg2 b99) b599
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u3x3 h.g37.c3336 (neg2 b602) (neg2 b359) b14

theorem d22301 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 35 ∨ v 60 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b44 : ¬ v 44 := u7x1 (d22016 v h) (neg2 b35) (neg2 b3) b422 (neg2 b33) b60 (neg2 b377)
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d22302 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 34 ∨ ¬ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b612 : ¬ v 612 := u1x0 (d22295 v h) 
  have b584 : ¬ v 584 := u1x0 (d22285 v h) 
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u7x7 (d19701 v h) (neg2 b281) b584 b614 b586 b612 b583 b34

theorem d22303 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 35 ∨ v 60 ∨ v 6 ∨ v 34 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b329 : ¬ v 329 := u3x0 (d22302 v h) b34 (neg2 b281)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b78 : v 78 := u10x0 (d22300 v h) (neg2 b377) (neg2 b35) b411 b60 b6 b34 (neg2 b413) (neg2 b3) (neg2 b33)
  have b378 : ¬ v 378 := u7x1 (d22301 v h) b329 (neg2 b377) (neg2 b35) b60 (neg2 b3) (neg2 b33)
  exact u2x2 h.g27.c2403 b378 (neg2 b78)

theorem d22304 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 60 ∨ v 6 ∨ v 34 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b26 : ¬ v 26 := u8x0 (d22299 v h) (neg2 b35) b60 b6 b34 (neg2 b413) (neg2 b3) (neg2 b33)
  have b377 : ¬ v 377 := u8x0 (d22303 v h) (neg2 b35) b60 b6 b34 (neg2 b413) (neg2 b3) (neg2 b33)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b159 : v 159 := u12x0 (d21189 v h) b78 b92 b17 b34 (neg2 b35) (neg2 b27) b26 (neg2 b21) (neg2 b20) (neg2 b29) b58
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b24 : ¬ v 24 := u3x0 (d18666 v h) (neg2 b40) (neg2 b20)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  exact u10x10 (d6592 v h) b78 (neg2 b21) b26 b149 b154 b153 (neg2 b29) (neg2 b61) b148 b18

theorem d22305 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 34 ∨ ¬ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b37 : ¬ v 37 := u1x0 (d22279 v h) 
  have b612 : ¬ v 612 := u1x0 (d22295 v h) 
  have b584 : ¬ v 584 := u1x0 (d22285 v h) 
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  exact u7x7 (d19701 v h) (neg2 b281) b584 b614 b586 b612 b583 b34

theorem d22306 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 34 ∨ ¬ v 413 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u7x2 (d22304 v h) (neg2 b35) b60 b34 (neg2 b413) (neg2 b3) (neg2 b33)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d22307 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b347 : ¬ v 347 := u3x0 (d22305 v h) b34 (neg2 b281)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b60 : ¬ v 60 := u5x0 (d9977 v h) (neg2 b376) b34 b517 b518
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  exact u6x6 (d22306 v h) b60 (neg2 b35) (neg2 b33) b34 (neg2 b413) (neg2 b3)

theorem d22308 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 6 ∨ ¬ v 35 ∨ v 4 ∨ ¬ v 34 ∨ ¬ v 281 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : v 286 := u5x4 (d18857 v h) (neg2 b281) b89 b283 b285
  have b99 : v 99 := u10x8 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b78 b92 b148 b18 (neg2 b29) (neg2 b20)
  exact u3x3 h.g15.c1373 (neg2 b286) (neg2 b99) b4

theorem d22309 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b548 : ¬ v 548 := u1x0 (d22272 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b544 : ¬ v 544 := u1x0 (d22289 v h) 
  have b580 : ¬ v 580 := u1x0 (d22284 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b34 : v 34 := u4x0 (d22307 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b377 : v 377 := u7x0 (d22308 v h) b6 (neg2 b35) b4 (neg2 b34) (neg2 b281) (neg2 b33)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b378 : ¬ v 378 := u7x1 (d22301 v h) b329 (neg2 b377) (neg2 b35) b60 (neg2 b3) (neg2 b33)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b94 : ¬ v 94 := u12x1 (d14900 v h) b26 b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b99 : v 99 := u10x8 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b78 b92 b148 b18 (neg2 b29) (neg2 b20)
  exact u4x4 (d18965 v h) (neg2 b99) b8 b207 b208

theorem d22310 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 411 ∨ v 6 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b544 : ¬ v 544 := u1x0 (d22289 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b35 : ¬ v 35 := u4x0 (d22309 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b34 : v 34 := u4x0 (d22307 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u3x2 (d10450 v h) (neg2 b444) (neg2 b413)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g31.c2741 (neg2 b546) (neg2 b359) b14

theorem d22311 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 6 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b548 : ¬ v 548 := u1x0 (d22272 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b19 : ¬ v 19 := u1x0 (d22294 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b34 : v 34 := u4x0 (d22307 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b136 : v 136 := u6x0 (d22310 v h) b411 b6 (neg2 b413) (neg2 b3) (neg2 b33)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b68 : v 68 := u2x1 (d21824 v h) (neg2 b136)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b323 : ¬ v 323 := u8x0 (d15899 v h) b19 (neg2 b281) b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  exact u2x2 h.g24.c2112 (neg2 b398) b323

theorem d22312 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b548 : ¬ v 548 := u1x0 (d22272 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b380 : v 380 := u1x0 (d22288 v h) 
  have b381 : v 381 := u1x0 (d22282 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b34 : v 34 := u4x0 (d22307 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b377 : ¬ v 377 := u5x0 (d22311 v h) b6 (neg2 b413) (neg2 b3) (neg2 b33)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b411 : v 411 := u6x1 (d22310 v h) b136 b6 (neg2 b413) (neg2 b3) (neg2 b33)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b14 : v 14 := u3x2 h.g24.c2171 (neg2 b411) (neg2 b381)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d22313 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b572 : ¬ v 572 := u1x0 (d22283 v h) 
  have b544 : ¬ v 544 := u1x0 (d22289 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b620 : ¬ v 620 := u1x0 (d22281 v h) 
  have b564 : ¬ v 564 := u1x0 (d22293 v h) 
  have b592 : ¬ v 592 := u1x0 (d22287 v h) 
  have b349 : ¬ v 349 := u1x0 (d22072 v h) 
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b600 : ¬ v 600 := u2x0 (d18699 v h) b8
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b138 : ¬ v 138 := u3x2 (d10450 v h) (neg2 b444) (neg2 b413)
  have b34 : v 34 := u4x0 (d22307 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b35 : ¬ v 35 := u4x0 (d22309 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b6 : v 6 := u4x0 (d22312 v h) (neg2 b413) (neg2 b3) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b602 : ¬ v 602 := u3x0 h.g37.c3334 (neg2 b347) b10
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b92 : ¬ v 92 := u6x5 (d10197 v h) (neg2 b281) b4 b574 b572 b571
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b69 : ¬ v 69 := u3x0 (d10443 v h) b137 b138
  have b2 : v 2 := u5x0 (d18214 v h) b142 b143 b144 b69
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b49 : v 49 := u7x1 (d19375 v h) (neg2 b275) b349 (neg2 b347) b620 b592 b564
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d22314 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 281 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b19 : ¬ v 19 := u1x0 (d22294 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b413 : ¬ v 413 := u3x0 (d22313 v h) (neg2 b3) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b414 : v 414 := u3x1 (d8262 v h) (neg2 b78) b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : v 34 := u3x1 (d22302 v h) (neg2 b329) (neg2 b281)
  have b18 : ¬ v 18 := u3x2 (d18683 v h) (neg2 b34) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b69 : ¬ v 69 := u10x9 (d19539 v h) (neg2 b63) b4 b507 b411 b543 (neg2 b444) b10 b35 b8
  have b68 : ¬ v 68 := u8x4 (d15784 v h) b19 (neg2 b281) b578 b550 (neg2 b61) (neg2 b376) b18
  exact u4x4 (d10549 v h) (neg2 b63) b68 b69 b70

theorem d22315 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 6 ∨ ¬ v 281 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b381 : v 381 := u1x0 (d22282 v h) 
  have b78 : ¬ v 78 := u5x0 (d22314 v h) (neg2 b6) (neg2 b281) (neg2 b3) (neg2 b33)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b413 : ¬ v 413 := u3x0 (d22313 v h) (neg2 b3) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d22316 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 281 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b18 : v 18 := u5x0 (d22315 v h) (neg2 b6) (neg2 b281) (neg2 b3) (neg2 b33)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b347 : ¬ v 347 := u3x0 (d22305 v h) b34 (neg2 b281)
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d22317 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 281 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr z))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b26 : ¬ v 26 := u4x0 (d19060 v h) (neg2 b63) (neg2 b444) (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b329 : ¬ v 329 := u3x0 (d22302 v h) b34 (neg2 b281)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d22318 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b548 : ¬ v 548 := u1x0 (d22272 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b380 : v 380 := u1x0 (d22288 v h) 
  have b381 : v 381 := u1x0 (d22282 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b413 : ¬ v 413 := u3x0 (d22313 v h) (neg2 b3) (neg2 b33)
  have b6 : ¬ v 6 := u4x0 (d22316 v h) (neg2 b281) (neg2 b3) (neg2 b33)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b18 : ¬ v 18 := u3x0 (d22317 v h) (neg2 b281) b413
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b14 : v 14 := u3x2 h.g24.c2171 (neg2 b411) (neg2 b381)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d22319 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b380 : v 380 := u1x0 (d22288 v h) 
  have b381 : v 381 := u1x0 (d22282 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b14 : v 14 := u3x2 h.g24.c2171 (neg2 b411) (neg2 b381)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d22320 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 25 ∨ ¬ v 35 ∨ ¬ v 14 ∨ v 58 ∨ ¬ v 329 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b79 : ¬ v 79 := u1x0 (d22270 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b580 : ¬ v 580 := u1x0 (d22284 v h) 
  have b544 : ¬ v 544 := u1x0 (d22289 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b380 : v 380 := u1x0 (d22288 v h) 
  have b584 : ¬ v 584 := u1x0 (d22285 v h) 
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d22319 v h) b18
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b98 : v 98 := u7x0 (d19573 v h) (neg2 b21) b118 b25 (neg2 b29) b58 (neg2 b69)
  have b243 : v 243 := u3x2 (d18846 v h) (neg2 b98) b9
  have b13 : v 13 := u5x1 (d19561 v h) (neg2 b98) b79 (neg2 b35) (neg2 b84)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b22 : v 22 := u10x8 (d12160 v h) (neg2 b329) b576 b543 b4 (neg2 b85) b18 b575 b544 (neg2 b93)
  have b26 : v 26 := u12x0 (d14900 v h) (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b583 : ¬ v 583 := u3x0 h.g36.c3136 (neg2 b380) b38
  have b586 : v 586 := u6x2 (d10216 v h) b38 (neg2 b305) (neg2 b95) b584 b583
  exact u3x3 h.g36.c3157 (neg2 b586) (neg2 b329) b34

theorem d22321 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 58 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b86 : ¬ v 86 := u3x2 (d21531 v h) b68 b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b413 : ¬ v 413 := u3x0 (d22313 v h) (neg2 b3) (neg2 b33)
  have b411 : ¬ v 411 := u2x0 (d22319 v h) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b281 : ¬ v 281 := u3x0 (d22318 v h) (neg2 b3) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u5x0 (d8224 v h) b193 b172 b192 (neg2 b444)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b94 : ¬ v 94 := u7x0 (d22320 v h) b25 (neg2 b35) (neg2 b14) b58 (neg2 b329) b18
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b78 : v 78 := u10x3 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b92 b148 b18 (neg2 b29) b99 (neg2 b20)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  exact u8x8 (d19298 v h) b281 (neg2 b3) b60 (neg2 b378) (neg2 b35) (neg2 b33) b8 (neg2 b377)

theorem d22322 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b381 : v 381 := u1x0 (d22282 v h) 
  have b544 : ¬ v 544 := u1x0 (d22289 v h) 
  have b380 : v 380 := u1x0 (d22288 v h) 
  have b413 : ¬ v 413 := u3x0 (d22313 v h) (neg2 b3) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b411 : ¬ v 411 := u2x0 (d22319 v h) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b14 : ¬ v 14 := u5x0 (d22321 v h) b58 b18 (neg2 b3) (neg2 b33)
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b546 : v 546 := u6x2 (d10137 v h) b14 (neg2 b311) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d22323 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b19 : ¬ v 19 := u1x0 (d22294 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b281 : ¬ v 281 := u3x0 (d22318 v h) (neg2 b3) (neg2 b33)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b413 : ¬ v 413 := u3x0 (d22313 v h) (neg2 b3) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b411 : ¬ v 411 := u2x0 (d22319 v h) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b58 : v 58 := u4x0 (d22322 v h) b18 (neg2 b3) (neg2 b33)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b93 : ¬ v 93 := u6x3 (d21969 v h) b17 b578 b398 (neg2 b444) (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b68 : ¬ v 68 := u7x6 (d16279 v h) b19 b578 b550 b17 (neg2 b275) (neg2 b61)
  exact u2x2 (d21147 v h) b173 b68

theorem d22324 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b37 : ¬ v 37 := u1x0 (d22279 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b281 : ¬ v 281 := u3x0 (d22318 v h) (neg2 b3) (neg2 b33)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b18 : v 18 := u3x0 (d22323 v h) (neg2 b3) (neg2 b33)
  have b583 : ¬ v 583 := u2x0 (d21917 v h) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d19060 v h) (neg2 b63) (neg2 b444) (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b35 : ¬ v 35 := u8x4 (d19298 v h) b281 (neg2 b3) b60 (neg2 b378) (neg2 b33) b8 (neg2 b377)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b299 : ¬ v 299 := u6x0 (d19698 v h) b586 b583 b37 (neg2 b63) b614
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d22325 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b548 : ¬ v 548 := u1x0 (d22272 v h) 
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b3 : ¬ v 3 := u2x0 (d22324 v h) (neg2 b33)
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u6x0 (d18359 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b18)
  exact u6x6 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b323) (neg2 b68)

theorem d22326 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b576 : ¬ v 576 := u1x0 (d22271 v h) 
  have b3 : ¬ v 3 := u2x0 (d22324 v h) (neg2 b33)
  have b136 : ¬ v 136 := u2x0 (d21823 v h) b3
  have b18 : ¬ v 18 := u2x0 (d22325 v h) (neg2 b33)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  exact u2x2 h.g25.c2205 (neg2 b418) b329

theorem d22327 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected z)
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b3 : ¬ v 3 := u2x0 (d22324 v h) (neg2 b33)
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b18 : ¬ v 18 := u2x0 (d22325 v h) (neg2 b33)
  have b275 : ¬ v 275 := u2x0 (d22326 v h) (neg2 b33)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  exact u10x10 (d22051 v h) (neg2 b444) (neg2 b33) (neg2 b378) (neg2 b68) b550 b578 (neg2 b53) (neg2 b323) b18 (neg2 b21)

theorem d22328 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b583 : v 583 := Classical.byContradiction (fun z => rejected z)
  have b33 : ¬ v 33 := u1x0 (d22327 v h) 
  exact u2x2 (d8439 v h) (neg2 b583) b33

theorem d22330 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b583 : ¬ v 583 := u1x0 (d22328 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b37 : ¬ v 37 := u1x0 (d22279 v h) 
  have b33 : ¬ v 33 := u1x0 (d22327 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u4x3 (d19384 v h) b33 (neg2 b21) b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b299 : ¬ v 299 := u6x0 (d19964 v h) (neg2 b323) (neg2 b63) b33 b37 b583
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b35 : v 35 := u5x2 (d9981 v h) (neg2 b61) (neg2 b377) b522 b521
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  exact u3x3 (d18652 v h) (neg2 b35) (neg2 b5) (neg2 b7)

theorem d22331 (v : Nat → Prop) (h : Inputs v) : v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected z
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b27 : v 27 := u1x0 (d22276 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : v 61 := u1x0 (d22268 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b37 : ¬ v 37 := u1x0 (d22279 v h) 
  have b33 : ¬ v 33 := u1x0 (d22327 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b69 : ¬ v 69 := u4x3 (d19384 v h) b33 (neg2 b21) b18
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  have b275 : v 275 := u2x0 (d22330 v h) b18
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u6x0 (d9495 v h) (neg2 b275) b33 b37 b9 (neg2 b379)
  have b5 : v 5 := u8x3 (d15198 v h) b323 (neg2 b27) b9 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x0 (d20515 v h) b33 b508 b37 (neg2 b58)
  exact u7x7 (d19724 v h) (neg2 b347) (neg2 b275) b33 (neg2 b20) (neg2 b63) b614 (neg2 b444)

theorem d22340 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected z)
  have b18 : v 18 := u1x0 (d22331 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u4x4 (d19060 v h) (neg2 b26) (neg2 b63) (neg2 b444) (neg2 b18)

theorem d22342 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected z)
  have b26 : ¬ v 26 := u1x0 (d22340 v h) 
  exact u2x2 (d18655 v h) b26 (neg2 b60)

theorem d22346 (v : Nat → Prop) (h : Inputs v) : v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected z
  have b60 : ¬ v 60 := u1x0 (d22342 v h) 
  have b18 : v 18 := u1x0 (d22331 v h) 
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d22347 (v : Nat → Prop) (h : Inputs v) : v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected z
  have b60 : ¬ v 60 := u1x0 (d22342 v h) 
  have b18 : v 18 := u1x0 (d22331 v h) 
  exact u3x3 (d21137 v h) b2 b60 (neg2 b18)

theorem d22350 (v : Nat → Prop) (h : Inputs v) : v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected z
  have b58 : v 58 := u1x0 (d22346 v h) 
  exact u2x2 h.g27.c2402 b378 (neg2 b58)

theorem d22352 (v : Nat → Prop) (h : Inputs v) : v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected z
  have b58 : v 58 := u1x0 (d22346 v h) 
  exact u2x2 h.g29.c2528 b379 (neg2 b58)

theorem d22357 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected z)
  have b2 : v 2 := u1x0 (d22347 v h) 
  have b18 : v 18 := u1x0 (d22331 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d22360 (v : Nat → Prop) (h : Inputs v) : v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected z
  have b7 : ¬ v 7 := u1x0 (d22357 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u1x0 (d22273 v h) 
  have b20 : v 20 := u1x0 (d22269 v h) 
  have b37 : ¬ v 37 := u1x0 (d22279 v h) 
  have b379 : v 379 := u1x0 (d22352 v h) 
  have b378 : v 378 := u1x0 (d22350 v h) 
  have b33 : ¬ v 33 := u1x0 (d22327 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u10x10 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)

theorem d22368 (v : Nat → Prop) (h : Inputs v) : v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected z
  have b59 : v 59 := u1x0 (d22360 v h) 
  exact u2x2 (d18659 v h) (neg2 b59) b25

theorem d22372 (v : Nat → Prop) (h : Inputs v) : v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected z
  have b59 : v 59 := u1x0 (d22360 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u3x3 h.g26.c2301 (neg2 b444) (neg2 b59) b17

theorem d22381 (v : Nat → Prop) (h : Inputs v) : False := by
  have b17 : v 17 := u1x0 (d22372 v h) 
  have b25 : v 25 := u1x0 (d22368 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b444 : v 444 := u1x0 (d22267 v h) 
  exact u4x4 (d19364 v h) (neg2 b63) (neg2 b25) (neg2 b17) (neg2 b444)

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d22381 v h
end Cached8101.AsymSevenEight
