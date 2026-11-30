import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup20

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12375 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 476 ∨ v 475 ∨ ¬ v 414 ∨ v 257 ∨ ¬ v 3 ∨ v 168 ∨ v 158 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b507 : ¬ v 507 := u14x0 (d12374 v h) b243 (neg2 b37) b425 (neg2 b3) b168 b158 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b18) b159 (neg2 b60) b241
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b477 : ¬ v 477 := u4x0 (d12327 v h) (neg2 b509) (neg2 b317) (neg2 b37)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  exact u10x10 (d12293 v h) b614 b33 (neg2 b378) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)

theorem d12376 (v : Nat → Prop) (h : Inputs v) : v 299 ∨ v 133 ∨ v 425 ∨ ¬ v 329 ∨ ¬ v 3 ∨ v 158 ∨ ¬ v 62 ∨ v 17 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 113 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : ¬ v 299 := fun z => rejected (Or.inl z)
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inl z))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b507 : v 507 := u5x4 (d10126 v h) b34 (neg2 b329) b509 b508
  have b376 : ¬ v 376 := u5x1 (d9977 v h) (neg2 b60) b34 b517 b518
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b426 : v 426 := u5x3 (d9911 v h) (neg2 b62) b376 b8 b425
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b56 : v 56 := u2x1 h.g8.c725 (neg2 b134)
  exact u4x4 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b52) (neg2 b56)

theorem d12377 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 414 ∨ v 257 ∨ ¬ v 3 ∨ v 168 ∨ v 158 ∨ v 7 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b299 : v 299 := u14x0 (d12376 v h) b133 b425 (neg2 b329) (neg2 b3) b158 (neg2 b62) b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b476 : v 476 := u15x1 (d12375 v h) (neg2 b37) b475 (neg2 b414) b257 (neg2 b3) b168 b158 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b507 : ¬ v 507 := u14x0 (d12374 v h) b243 (neg2 b37) b425 (neg2 b3) b168 b158 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b18) b159 (neg2 b60) b241
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12378 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b137 : v 137 := u5x2 (d10393 v h) b34 (neg2 b75) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b414 : v 414 := u10x0 (d12373 v h) b92 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b208 : ¬ v 208 := u14x0 (d12377 v h) (neg2 b414) b257 (neg2 b3) b168 b158 b7 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b476 : v 476 := u15x1 (d12375 v h) (neg2 b37) b475 (neg2 b414) b257 (neg2 b3) b168 b158 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b539 : ¬ v 539 := u2x0 h.g30.c2667 (neg2 b81)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b157 : v 157 := u6x4 (d9821 v h) (neg2 b81) (neg2 b75) b158 b159 b34
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b33 : v 33 := u15x5 (d12288 v h) (neg2 b2) b179 (neg2 b37) b614 b257 (neg2 b378) b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d12379 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 37 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b281 : ¬ v 281 := u13x1 (d12367 v h) b33 (neg2 b614) b476 (neg2 b3) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u16x0 (d12276 v h) (neg2 b2) (neg2 b37) (neg2 b614) (neg2 b3) b280 b33 b476 b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d12380 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b476 : v 476 := u14x0 (d12379 v h) (neg2 b37) (neg2 b8) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b9 : ¬ v 9 := u4x0 h.g1.c108 (neg2 b13) (neg2 b37) (neg2 b39)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  exact u3x3 h.g35.c3078 (neg2 b578) (neg2 b347) b21

theorem d12381 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b37 : ¬ v 37 := u13x0 (d12380 v h) (neg2 b208) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  exact u4x4 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b38) (neg2 b39)

theorem d12382 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 32 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u12x0 (d12381 v h) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b28 : ¬ v 28 := u4x0 h.g5.c439 (neg2 b29) (neg2 b36) (neg2 b37)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u14x2 (d12379 v h) b476 (neg2 b37) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u5x2 (d10363 v h) b32 (neg2 b365) b476 b475
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u7x7 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b297 b294

theorem d12383 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 9 ∨ ¬ v 26 ∨ ¬ v 476 ∨ v 259 ∨ ¬ v 347 ∨ ¬ v 37 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 62 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b1 : v 1 := u15x1 (d12264 v h) (neg2 b347) b9 (neg2 b365) b540 b373 b21 b257 b33 b508 (neg2 b36) (neg2 b20) b258 (neg2 b73) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b393 : v 393 := u5x2 (d9719 v h) (neg2 b62) (neg2 b378) b394 b7
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : ¬ v 45 := u4x3 h.g6.c523 (neg2 b36) (neg2 b37) (neg2 b44)
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d12384 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u12x0 (d12381 v h) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g5.c445 (neg2 b29) (neg2 b37) (neg2 b40)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b476 : v 476 := u14x0 (d12382 v h) b32 (neg2 b37) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b33 : v 33 := u17x0 (d12383 v h) b9 (neg2 b26) (neg2 b476) b259 (neg2 b347) (neg2 b37) (neg2 b614) b7 (neg2 b2) (neg2 b62) b508 (neg2 b36) (neg2 b20) b258 (neg2 b73) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d12385 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b509 : v 509 := u13x0 (d12384 v h) (neg2 b37) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u12x0 (d12381 v h) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b28 : ¬ v 28 := u4x0 h.g5.c439 (neg2 b29) (neg2 b36) (neg2 b37)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u14x2 (d12379 v h) b476 (neg2 b37) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u7x7 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b297 b294

theorem d12386 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 37 ∨ v 208 ∨ v 207 ∨ ¬ v 36 ∨ v 242 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  exact u4x4 h.g6.c523 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d12387 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u12x0 (d12381 v h) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b509 : v 509 := u13x0 (d12384 v h) (neg2 b37) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b476 : v 476 := u13x0 (d12385 v h) (neg2 b37) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b103 : ¬ v 103 := u7x0 (d12386 v h) (neg2 b37) b208 b207 (neg2 b36) b242 (neg2 b69)
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b301 : v 301 := u7x3 (d10036 v h) b9 (neg2 b84) (neg2 b299) b300 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  exact u3x3 h.g39.c3453 (neg2 b614) (neg2 b323) b33

theorem d12388 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 208 ∨ v 207 ∨ v 242 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b298 : v 298 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b103 : v 103 := u2x1 h.g16.c1461 (neg2 b298)
  have b28 : v 28 := u3x2 h.g17.c1465 (neg2 b298) (neg2 b101)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  exact u4x4 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d12389 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 509 ∨ v 514 ∨ v 304 ∨ ¬ v 3 ∨ ¬ v 614 ∨ ¬ v 92 ∨ ¬ v 173 ∨ v 443 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 300 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b297 : v 297 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b8 : v 8 := u3x2 h.g16.c1456 (neg2 b297) (neg2 b92)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b303 : v 303 := u6x4 (d10035 v h) b89 (neg2 b299) b301 b300 b304
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  exact u3x3 h.g17.c1501 (neg2 b303) (neg2 b92) b10

theorem d12390 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u12x0 (d12381 v h) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b37 : ¬ v 37 := u12x0 (d12387 v h) (neg2 b3) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u13x0 (d12389 v h) (neg2 b509) b514 b304 (neg2 b3) (neg2 b614) (neg2 b92) (neg2 b173) b443 (neg2 b36) (neg2 b20) b300 (neg2 b69)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u7x1 (d10375 v h) b477 b475 (neg2 b509) b208 b207 b206
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b301 : v 301 := u7x3 (d10036 v h) b9 (neg2 b84) (neg2 b299) b300 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  exact u3x3 h.g39.c3453 (neg2 b614) (neg2 b323) b33

theorem d12391 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 509 ∨ v 21 ∨ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 6 ∨ v 7 ∨ v 17 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b378 : ¬ v 378 := u16x8 (d12308 v h) (neg2 b347) b375 (neg2 b6) b157 b3 b7 b414 b21 b17 b34 (neg2 b36) (neg2 b20) (neg2 b93) b159 (neg2 b75)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d12392 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 509 ∨ v 179 ∨ v 21 ∨ ¬ v 37 ∨ v 5 ∨ v 248 ∨ v 157 ∨ ¬ v 365 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b9 : ¬ v 9 := u4x0 h.g1.c108 (neg2 b13) (neg2 b37) (neg2 b39)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  exact u9x9 (d12310 v h) b40 b369 b259 b509 (neg2 b365) b21 b508 b258 (neg2 b60)

theorem d12393 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 37 ∨ ¬ v 208 ∨ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 92 ∨ ¬ v 2 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b33 : v 33 := u16x0 (d12391 v h) b509 b21 b3 (neg2 b614) b414 (neg2 b6) b7 b17 b34 (neg2 b36) (neg2 b20) (neg2 b93) b159 (neg2 b60) (neg2 b69)
  have b378 : v 378 := u16x0 (d12392 v h) b509 b179 b21 (neg2 b37) b5 b248 b157 (neg2 b365) (neg2 b2) b34 (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b84)
  have b476 : v 476 := u14x4 (d12313 v h) (neg2 b2) (neg2 b614) (neg2 b37) (neg2 b33) (neg2 b378) b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b275 : ¬ v 275 := u10x0 (d12344 v h) b576 b572 (neg2 b8) (neg2 b365) (neg2 b92) b3 b17 (neg2 b20) (neg2 b93)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b9 : ¬ v 9 := u4x0 h.g1.c108 (neg2 b13) (neg2 b37) (neg2 b39)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52) (neg2 b53)

theorem d12394 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 208 ∨ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 92 ∨ ¬ v 2 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b509 : v 509 := u16x0 (d12393 v h) (neg2 b37) (neg2 b208) b3 (neg2 b614) b414 (neg2 b92) (neg2 b2) b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  exact u6x6 (d10206 v h) b21 (neg2 b299) b576 b578 b575 (neg2 b93)

theorem d12395 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 13 ∨ v 21 ∨ ¬ v 39 ∨ v 367 ∨ v 509 ∨ ¬ v 365 ∨ v 508 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b40 : v 40 := u9x0 (d12310 v h) b369 b259 b509 (neg2 b365) b21 b508 b258 (neg2 b60)
  have b15 : v 15 := u6x0 (d10115 v h) (neg2 b84) (neg2 b365) b367 b366 b369
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d12396 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 367 ∨ ¬ v 26 ∨ ¬ v 94 ∨ ¬ v 365 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 366 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b369 : v 369 := u6x5 (d10115 v h) b15 (neg2 b84) (neg2 b365) b367 b366
  exact u3x3 h.g22.c2012 (neg2 b369) (neg2 b94) b32

theorem d12397 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 470 ∨ v 292 ∨ v 5 ∨ v 35 ∨ v 19 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 291 ∨ v 157 ∨ ¬ v 365 ∨ ¬ v 2 ∨ ¬ v 62 ∨ v 575 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b469 : ¬ v 469 := u2x0 h.g27.c2383 b287
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u5x0 (d9947 v h) b377 b23 b470 b469
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b24 : ¬ v 24 := u9x0 (d12396 v h) b367 (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b52 : ¬ v 52 := u4x3 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b563 : ¬ v 563 := u3x0 h.g33.c2922 (neg2 b381) b55
  exact u5x5 (d10177 v h) b55 (neg2 b311) (neg2 b90) b564 b563

theorem d12399 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 374 ∨ ¬ v 26 ∨ ¬ v 94 ∨ ¬ v 365 ∨ v 373 ∨ ¬ v 2 ∨ v 17 ∨ ¬ v 18 ∨ v 366 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b367 : v 367 := u9x1 (d12396 v h) (neg2 b24) (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  exact u2x2 h.g22.c1993 (neg2 b367) b83

theorem d12400 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b3 : ¬ v 3 := u11x0 (d12390 v h) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b37 : ¬ v 37 := u15x0 (d12394 v h) (neg2 b208) b3 (neg2 b614) b414 (neg2 b92) (neg2 b2) b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b507 : ¬ v 507 := u21x0 (d12397 v h) b470 b292 b5 b35 b19 (neg2 b26) (neg2 b94) b291 b157 (neg2 b365) (neg2 b2) (neg2 b62) b575 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b275 : ¬ v 275 := u10x0 (d12344 v h) b576 b572 (neg2 b8) (neg2 b365) (neg2 b92) b3 b17 (neg2 b20) (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b578 : ¬ v 578 := u11x0 (d12399 v h) b374 (neg2 b26) (neg2 b94) (neg2 b365) b373 (neg2 b2) b17 (neg2 b18) b366 (neg2 b84)
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2112 (neg2 b398) b323

theorem d12401 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 217 ∨ ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 347 ∨ ¬ v 29 ∨ v 475 ∨ v 3 ∨ ¬ v 365 ∨ v 414 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 62 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b32 : ¬ v 32 := u4x1 h.g5.c445 (neg2 b29) (neg2 b37) (neg2 b40)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b476 : v 476 := u11x9 (d12220 v h) (neg2 b40) (neg2 b347) b475 (neg2 b29) (neg2 b92) (neg2 b365) b571 b572 b8 (neg2 b37)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b10 : ¬ v 10 := u4x0 h.g3.c249 (neg2 b16) (neg2 b37) (neg2 b40)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  exact u3x3 h.g34.c3037 (neg2 b574) (neg2 b347) b10

theorem d12402 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 29 ∨ v 475 ∨ v 507 ∨ v 3 ∨ ¬ v 614 ∨ v 414 ∨ ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 62 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b33 : v 33 := u16x0 (d12391 v h) b509 b21 b3 (neg2 b614) b414 (neg2 b6) b7 b17 b34 (neg2 b36) (neg2 b20) (neg2 b93) b159 (neg2 b60) (neg2 b69)
  have b59 : ¬ v 59 := u8x0 (d12307 v h) (neg2 b347) (neg2 b6) b3 b414 b21 b17 (neg2 b93)
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b8 : v 8 := u15x0 (d12401 v h) b217 (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b29) b475 b3 (neg2 b365) b414 (neg2 b92) b373 (neg2 b2) (neg2 b62) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : ¬ v 574 := u3x0 h.g34.c3039 (neg2 b365) b16
  have b275 : ¬ v 275 := u5x1 (d10481 v h) b3 b574 b572 (neg2 b92)
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12403 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 576 ∨ v 572 ∨ ¬ v 8 ∨ ¬ v 299 ∨ v 571 ∨ ¬ v 365 ∨ ¬ v 92 ∨ v 575 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  exact u4x4 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20) (neg2 b24)

theorem d12404 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 374 ∨ ¬ v 8 ∨ v 413 ∨ v 411 ∨ ¬ v 365 ∨ v 414 ∨ v 373 ∨ ¬ v 2 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  exact u2x2 h.g37.c3247 b382 b66

theorem d12405 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b3 : ¬ v 3 := u11x0 (d12390 v h) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b208 : ¬ v 208 := u11x0 (d12400 v h) (neg2 b614) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b509 : v 509 := u18x0 (d12402 v h) (neg2 b29) b475 b507 b3 (neg2 b614) b414 (neg2 b92) (neg2 b2) (neg2 b62) b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b275 : ¬ v 275 := u10x0 (d12344 v h) b576 b572 (neg2 b8) (neg2 b365) (neg2 b92) b3 b17 (neg2 b20) (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b578 : ¬ v 578 := u12x0 (d12404 v h) b374 (neg2 b8) b413 b411 (neg2 b365) b414 b373 (neg2 b2) b17 (neg2 b20) (neg2 b18)
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d12406 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 509 ∨ ¬ v 3 ∨ v 614 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b378 : ¬ v 378 := u10x2 (d12293 v h) b614 b33 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  exact u13x13 (d12257 v h) b614 b15 b40 (neg2 b24) b411 b373 (neg2 b62) b33 b612 b508 b34 (neg2 b20) (neg2 b102)

theorem d12407 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 114 ∨ v 507 ∨ v 509 ∨ ¬ v 3 ∨ v 78 ∨ v 614 ∨ ¬ v 6 ∨ v 540 ∨ ¬ v 173 ∨ v 17 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 113 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b305 : ¬ v 305 := u5x1 (d10272 v h) b38 b614 b612 (neg2 b102)
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b539 : v 539 := u5x3 (d10127 v h) b305 b542 b540 (neg2 b84)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b39)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  exact u2x2 h.g8.c692 (neg2 b123) b91

theorem d12408 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 3 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : ¬ v 614 := u10x0 (d12405 v h) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u12x0 (d12406 v h) b509 (neg2 b3) b614 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b58 : v 58 := u18x0 (d12407 v h) b114 b507 b509 (neg2 b3) b78 b614 (neg2 b6) b540 (neg2 b173) b17 b34 (neg2 b36) (neg2 b20) b113 (neg2 b102) (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b33 : v 33 := u10x1 (d12293 v h) b614 (neg2 b378) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d12409 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 3 ∨ v 614 ∨ v 253 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b378 : ¬ v 378 := u10x2 (d12293 v h) b614 b33 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d12410 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : ¬ v 614 := u10x0 (d12405 v h) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b509 : v 509 := u11x0 (d12408 v h) (neg2 b3) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b8 : ¬ v 8 := u13x0 (d12409 v h) (neg2 b37) (neg2 b40) (neg2 b3) b614 b253 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b103 : ¬ v 103 := u7x0 (d12386 v h) (neg2 b37) b208 b207 (neg2 b36) b242 (neg2 b69)
  have b476 : v 476 := u9x5 (d12326 v h) b208 (neg2 b509) (neg2 b317) b243 (neg2 b37) (neg2 b173) b242 b206
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  exact u7x7 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b303 b304

theorem d12411 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 10 ∨ v 21 ∨ v 576 ∨ v 572 ∨ ¬ v 8 ∨ v 571 ∨ ¬ v 317 ∨ ¬ v 92 ∨ v 575 ∨ ¬ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  exact u4x4 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20) (neg2 b24)

theorem d12413 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 444 ∨ ¬ v 347 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 580 ∨ v 576 ∨ v 572 ∨ ¬ v 8 ∨ v 571 ∨ ¬ v 317 ∨ ¬ v 6 ∨ ¬ v 92 ∨ v 575 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b10 : v 10 := u12x1 (d12411 v h) (neg2 b347) b21 b576 b572 (neg2 b8) b571 (neg2 b317) (neg2 b92) b575 (neg2 b20) (neg2 b93)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  exact u6x6 (d10210 v h) b32 (neg2 b317) b582 b579 (neg2 b94) b580

theorem d12414 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 509 ∨ v 580 ∨ v 576 ∨ v 445 ∨ v 572 ∨ v 35 ∨ ¬ v 8 ∨ v 3 ∨ v 413 ∨ ¬ v 317 ∨ v 414 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 2 ∨ v 443 ∨ v 575 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b21 : v 21 := u18x0 (d12413 v h) (neg2 b444) (neg2 b347) (neg2 b26) (neg2 b27) (neg2 b94) b580 b576 b572 (neg2 b8) b571 (neg2 b317) (neg2 b6) (neg2 b92) b575 (neg2 b20) (neg2 b93) (neg2 b18)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b275 : ¬ v 275 := u5x1 (d10481 v h) b3 b574 b572 (neg2 b92)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d12415 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 13 ∨ v 21 ∨ ¬ v 61 ∨ v 367 ∨ v 319 ∨ v 81 ∨ ¬ v 39 ∨ ¬ v 317 ∨ v 612 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  have b40 : v 40 := u8x2 (d8995 v h) (neg2 b257) b612 b367 b319 b24 b21 (neg2 b61)
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d12416 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 319 ∨ ¬ v 8 ∨ ¬ v 317 ∨ ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 318 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b321 : v 321 := u6x5 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319
  exact u3x3 h.g18.c1638 (neg2 b321) (neg2 b92) b16

theorem d12417 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 509 ∨ v 580 ∨ v 576 ∨ ¬ v 381 ∨ v 445 ∨ ¬ v 39 ∨ v 340 ∨ ¬ v 138 ∨ v 35 ∨ ¬ v 8 ∨ v 3 ∨ v 413 ∨ ¬ v 317 ∨ v 414 ∨ ¬ v 92 ∨ v 373 ∨ v 540 ∨ ¬ v 2 ∨ ¬ v 173 ∨ v 17 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b507 : v 507 := u24x0 (d12414 v h) (neg2 b26) (neg2 b27) (neg2 b94) b509 b580 b576 b445 b572 b35 (neg2 b8) b3 b413 (neg2 b317) b414 (neg2 b6) (neg2 b92) (neg2 b2) b443 b575 b508 (neg2 b20) (neg2 b93) (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b24 : ¬ v 24 := u10x0 (d12416 v h) b319 (neg2 b8) (neg2 b317) (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18) b318 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b40 : v 40 := u3x2 h.g29.c2550 (neg2 b507) (neg2 b382)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b13 : ¬ v 13 := u4x0 h.g1.c112 (neg2 b15) (neg2 b39) (neg2 b40)
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  exact u8x8 (d10985 v h) (neg2 b381) b11 (neg2 b84) b542 b13 b540 b375 b373

theorem d12418 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 572 ∨ ¬ v 8 ∨ v 3 ∨ v 413 ∨ ¬ v 317 ∨ v 414 ∨ ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b574 : v 574 := u6x2 (d10194 v h) (neg2 b317) b16 b572 b571 (neg2 b92)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  exact u2x2 h.g24.c2145 (neg2 b410) b323

theorem d12419 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 578 ∨ v 572 ∨ ¬ v 8 ∨ v 3 ∨ v 413 ∨ v 414 ∨ ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b275 : ¬ v 275 := u5x1 (d10481 v h) b3 b574 b572 (neg2 b92)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d12420 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 580 ∨ v 576 ∨ ¬ v 381 ∨ v 445 ∨ ¬ v 39 ∨ v 340 ∨ v 35 ∨ ¬ v 8 ∨ v 3 ∨ v 413 ∨ ¬ v 317 ∨ v 414 ∨ ¬ v 92 ∨ v 373 ∨ v 540 ∨ ¬ v 2 ∨ v 17 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b24 : ¬ v 24 := u11x0 (d12418 v h) b572 (neg2 b8) b3 b413 (neg2 b317) b414 (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18)
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b347 : ¬ v 347 := u11x0 (d12419 v h) (neg2 b578) b572 (neg2 b8) b3 b413 b414 (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : ¬ v 94 := u27x0 (d12417 v h) b509 b580 b576 (neg2 b381) b445 (neg2 b39) b340 (neg2 b138) b35 (neg2 b8) b3 b413 (neg2 b317) b414 (neg2 b92) b373 b540 (neg2 b2) (neg2 b173) b17 b508 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 (d12066 v h) (neg2 b507) (neg2 b173) b206 b208 b207

theorem d12421 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b614 : ¬ v 614 := u10x0 (d12405 v h) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b3 : ¬ v 3 := u10x0 (d12410 v h) b414 (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b24 : ¬ v 24 := u11x0 (d12418 v h) b572 (neg2 b8) b3 b413 (neg2 b317) b414 (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18)
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b444 : v 444 := u5x4 (d10348 v h) b23 (neg2 b359) b445 b443
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b509 : v 509 := u24x0 (d12420 v h) b580 b576 (neg2 b381) b445 (neg2 b39) b340 b35 (neg2 b8) b3 b413 (neg2 b317) b414 (neg2 b92) b373 b540 (neg2 b2) b17 b508 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b379 : ¬ v 379 := u9x5 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) b398 b409 b397
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d12422 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b414 : v 414 := u9x0 (d12421 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b103 : ¬ v 103 := u7x0 (d12386 v h) (neg2 b37) b208 b207 (neg2 b36) b242 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b301 : v 301 := u7x3 (d10036 v h) b9 (neg2 b84) (neg2 b299) b300 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b58 : ¬ v 58 := u3x1 h.g17.c1486 (neg2 b301) b9
  have b539 : ¬ v 539 := u2x0 h.g30.c2668 (neg2 b82)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  exact u3x3 h.g23.c2069 (neg2 b375) (neg2 b353) b11

theorem d12423 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u9x0 (d12422 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b414 : v 414 := u9x0 (d12421 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  exact u13x13 (d12409 v h) (neg2 b8) (neg2 b37) (neg2 b40) (neg2 b3) b614 b253 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)

theorem d12424 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b92 : v 92 := u9x0 (d12378 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b414 : v 414 := u9x0 (d12421 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b8 : v 8 := u9x0 (d12422 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b85 : ¬ v 85 := u7x1 (d10071 v h) b4 b334 b331 (neg2 b329) b333 b330
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b3 : ¬ v 3 := u9x0 (d12423 v h) (neg2 b2) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b509 : v 509 := u13x1 (d12350 v h) (neg2 b414) b339 (neg2 b138) (neg2 b2) (neg2 b173) b443 b508 b34 (neg2 b36) (neg2 b102) b336 (neg2 b69)
  have b16 : v 16 := u7x6 (d11245 v h) b4 (neg2 b317) (neg2 b329) (neg2 b60) b571 (neg2 b92)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u4x4 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36) (neg2 b40)

theorem d12425 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 21 ∨ v 24 ∨ v 509 ∨ v 144 ∨ v 8 ∨ ¬ v 365 ∨ v 414 ∨ v 2 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 93 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b39 : ¬ v 39 := u11x3 (d12395 v h) b24 (neg2 b13) b21 b367 b509 (neg2 b365) b508 (neg2 b93) (neg2 b60) (neg2 b84)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d12426 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 138 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b285 : v 285 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b4 : v 4 := u3x2 h.g15.c1366 (neg2 b285) (neg2 b92)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b42 : v 42 := u3x2 h.g9.c772 (neg2 b138) (neg2 b96)
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d12427 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 507 ∨ v 144 ∨ v 8 ∨ ¬ v 614 ∨ v 413 ∨ v 414 ∨ v 2 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  exact u15x15 (d12425 v h) b413 b21 b24 b509 b144 b8 (neg2 b365) b414 b2 (neg2 b62) b34 (neg2 b93) b159 (neg2 b60) (neg2 b84)

theorem d12428 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 303 ∨ ¬ v 299 ∨ ¬ v 13 ∨ v 301 ∨ v 79 ∨ ¬ v 29 ∨ v 208 ∨ v 207 ∨ v 192 ∨ v 187 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b103 : ¬ v 103 := u7x0 (d12386 v h) (neg2 b37) b208 b207 (neg2 b36) b242 (neg2 b69)
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  exact u4x4 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d12429 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 299 ∨ ¬ v 13 ∨ v 349 ∨ v 301 ∨ v 81 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 507 ∨ ¬ v 376 ∨ v 208 ∨ ¬ v 614 ∨ v 268 ∨ ¬ v 6 ∨ v 243 ∨ v 207 ∨ v 197 ∨ v 192 ∨ v 187 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b37 : ¬ v 37 := u15x0 (d12428 v h) b303 (neg2 b299) (neg2 b13) b301 b79 (neg2 b29) b208 b207 b192 b187 (neg2 b36) b194 (neg2 b60) (neg2 b69)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b48 : ¬ v 48 := u4x3 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b42)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b45 : ¬ v 45 := u4x2 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b47)
  exact u6x6 (d9896 v h) b81 (neg2 b76) b268 b267 b45 b269

theorem d12430 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 614 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b2 : ¬ v 2 := u8x0 (d12424 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b509 : v 509 := u16x0 (d12427 v h) b507 b144 b8 (neg2 b614) b413 b414 b2 (neg2 b62) b34 (neg2 b36) (neg2 b20) (neg2 b93) b159 (neg2 b60) (neg2 b84)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : v 21 := u27x0 (d12429 v h) (neg2 b299) (neg2 b13) b349 b301 b81 b79 (neg2 b3) (neg2 b29) b507 (neg2 b376) b208 (neg2 b614) b268 (neg2 b6) b243 b207 b197 b192 b187 b34 (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u7x0 (d10030 v h) (neg2 b84) b298 b295 (neg2 b293) b297 b294
  have b85 : ¬ v 85 := u7x1 (d10032 v h) b8 b298 b295 (neg2 b293) b297 b294
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d12431 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 509 ∨ ¬ v 614 ∨ v 414 ∨ v 373 ∨ v 2 ∨ v 17 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b374 : ¬ v 374 := u14x0 (d12278 v h) (neg2 b6) b2 b21 b414 (neg2 b365) b257 b33 b17 b508 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b73)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  exact u4x4 (d10300 v h) (neg2 b81) b374 b375 b373

theorem d12432 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 367 ∨ ¬ v 39 ∨ v 509 ∨ ¬ v 614 ∨ v 78 ∨ v 2 ∨ v 207 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b99 : ¬ v 99 := u8x0 (d12267 v h) b207 (neg2 b92) b243 (neg2 b37) (neg2 b36) b242 (neg2 b69)
  have b13 : ¬ v 13 := u11x1 (d12395 v h) b24 b21 (neg2 b39) b367 b509 (neg2 b365) b508 (neg2 b93) (neg2 b60) (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  exact u6x6 (d9808 v h) b78 (neg2 b57) b144 b143 b2 b142

theorem d12433 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 507 ∨ v 411 ∨ ¬ v 8 ∨ v 413 ∨ v 414 ∨ ¬ v 36 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b382 : ¬ v 382 := u3x1 h.g29.c2550 (neg2 b507) b40
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  exact u2x2 h.g37.c3247 b382 b66

theorem d12434 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 8 ∨ ¬ v 614 ∨ v 414 ∨ v 2 ∨ ¬ v 62 ∨ v 17 ∨ v 286 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b33 : v 33 := u13x0 (d12431 v h) b509 (neg2 b614) b414 b373 b2 b17 b508 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b73) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b7 : ¬ v 7 := u16x1 (d12358 v h) (neg2 b8) (neg2 b365) b157 b411 b414 b2 b575 b286 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u19x9 (d12356 v h) (neg2 b8) b7 (neg2 b365) b167 b157 b3 b414 (neg2 b92) b2 b17 b286 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b84)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b507 : v 507 := u14x0 (d12432 v h) b367 (neg2 b39) b509 (neg2 b614) b78 b2 b207 b508 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b60) (neg2 b69)
  have b24 : ¬ v 24 := u8x0 (d12433 v h) (neg2 b507) b411 (neg2 b8) b413 b414 (neg2 b36) (neg2 b20)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b52 : ¬ v 52 := u4x3 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b563 : ¬ v 563 := u3x0 h.g33.c2922 (neg2 b381) b55
  exact u5x5 (d10177 v h) b55 (neg2 b311) (neg2 b90) b564 b563

theorem d12435 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 39 ∨ v 59 ∨ ¬ v 444 ∨ ¬ v 509 ∨ ¬ v 614 ∨ v 123 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b380 : ¬ v 380 := u5x1 (d9722 v h) b59 b11 b401 b402
  exact u2x2 h.g30.c2653 b380 b64

theorem d12436 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 301 ∨ v 304 ∨ ¬ v 33 ∨ ¬ v 381 ∨ ¬ v 39 ∨ v 576 ∨ ¬ v 299 ∨ ¬ v 62 ∨ v 575 ∨ ¬ v 36 ∨ ¬ v 93 ∨ v 300 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b559 : ¬ v 559 := u3x0 h.g33.c2880 (neg2 b381) b47
  exact u5x5 (d10172 v h) b47 (neg2 b359) (neg2 b89) b559 b560

theorem d12437 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b2 : ¬ v 2 := u8x0 (d12424 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b8 : v 8 := u9x0 (d12430 v h) (neg2 b614) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b509 : v 509 := u15x0 (d12434 v h) (neg2 b8) (neg2 b614) b414 b2 (neg2 b62) b17 b286 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b59 : ¬ v 59 := u4x0 (d9743 v h) b449 b450 b17
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b33 : v 33 := u12x0 (d12435 v h) (neg2 b39) b59 (neg2 b444) (neg2 b509) (neg2 b614) b123 b373 (neg2 b36) (neg2 b20) b124 (neg2 b75)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b37 : ¬ v 37 := u12x0 (d12403 v h) b576 b572 (neg2 b8) (neg2 b299) b571 (neg2 b365) (neg2 b92) b575 (neg2 b36) (neg2 b20) (neg2 b93)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b7 : ¬ v 7 := u16x1 (d12358 v h) (neg2 b8) (neg2 b365) b157 b411 b414 b2 b575 b286 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u19x9 (d12356 v h) (neg2 b8) b7 (neg2 b365) b167 b157 b3 b414 (neg2 b92) b2 b17 b286 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b84)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b21 : v 21 := u14x0 (d12436 v h) b301 b304 (neg2 b33) (neg2 b381) (neg2 b39) b576 (neg2 b299) (neg2 b62) b575 (neg2 b36) (neg2 b93) b300 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b559 : ¬ v 559 := u3x0 h.g33.c2880 (neg2 b381) b47
  exact u5x5 (d10172 v h) b47 (neg2 b359) (neg2 b89) b559 b560

theorem d12438 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ v 614 ∨ v 2 ∨ ¬ v 62 ∨ v 17 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 113 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b114 : v 114 := u18x1 (d12407 v h) b58 b507 b509 (neg2 b3) b78 b614 (neg2 b6) b540 (neg2 b173) b17 b34 (neg2 b36) (neg2 b20) b113 (neg2 b102) (neg2 b60) (neg2 b84)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b374 : ¬ v 374 := u3x0 h.g23.c2063 (neg2 b317) b15
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  exact u3x3 h.g23.c2069 (neg2 b375) (neg2 b353) b11

theorem d12439 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : ¬ v 614 := u8x0 (d12437 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u8x0 (d12424 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : v 8 := u13x0 (d12438 v h) b509 b614 b2 (neg2 b62) b17 b34 (neg2 b36) (neg2 b20) b113 (neg2 b102) (neg2 b60) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b378 : ¬ v 378 := u10x2 (d12293 v h) b614 b33 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b114 : v 114 := u18x1 (d12407 v h) b58 b507 b509 (neg2 b3) b78 b614 (neg2 b6) b540 (neg2 b173) b17 b34 (neg2 b36) (neg2 b20) b113 (neg2 b102) (neg2 b60) (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b144 : ¬ v 144 := u2x0 h.g9.c792 (neg2 b98)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d12440 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 444 ∨ v 507 ∨ v 14 ∨ v 3 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 317 ∨ v 413 ∨ v 414 ∨ v 243 ∨ ¬ v 92 ∨ v 373 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b599 : ¬ v 599 := u2x0 (d8451 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b537 : ¬ v 537 := u2x0 h.g30.c2647 (neg2 b317)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b10 : v 10 := u12x1 (d12411 v h) (neg2 b347) b21 b576 b572 (neg2 b8) b571 (neg2 b317) (neg2 b92) b575 (neg2 b20) (neg2 b93)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b574 : v 574 := u6x2 (d10194 v h) (neg2 b317) b16 b572 b571 (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b99 : ¬ v 99 := u6x4 (d10250 v h) b14 (neg2 b311) b602 b600 b599
  have b538 : v 538 := u5x3 (d9996 v h) b63 (neg2 b382) b40 b537
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b56 : v 56 := u2x1 h.g30.c2651 (neg2 b538)
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b50 : ¬ v 50 := u4x2 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b56)
  have b55 : ¬ v 55 := u4x2 h.g2.c168 (neg2 b13) (neg2 b15) (neg2 b56)
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  exact u2x2 h.g10.c860 (neg2 b168) b55

theorem d12441 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 14 ∨ v 23 ∨ v 3 ∨ v 469 ∨ v 445 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 317 ∨ v 413 ∨ v 414 ∨ v 2 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b537 : ¬ v 537 := u2x0 h.g30.c2647 (neg2 b317)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b61 : v 61 := u5x0 (d9944 v h) (neg2 b381) b23 b470 b469
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b21 : v 21 := u20x0 (d12440 v h) (neg2 b444) b507 b14 b3 (neg2 b8) b509 (neg2 b317) b413 b414 b243 (neg2 b92) b373 b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b275 : ¬ v 275 := u5x1 (d10481 v h) b3 b574 b572 (neg2 b92)
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b40 : ¬ v 40 := u4x3 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b538 : v 538 := u5x3 (d9996 v h) b63 (neg2 b382) b40 b537
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b100 : ¬ v 100 := u6x2 (d10256 v h) b23 (neg2 b311) b604 b603 b606
  have b56 : v 56 := u2x1 h.g30.c2651 (neg2 b538)
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b55 : ¬ v 55 := u4x2 h.g2.c168 (neg2 b13) (neg2 b15) (neg2 b56)
  have b51 : ¬ v 51 := u4x2 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b56)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d12442 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : ¬ v 614 := u8x0 (d12437 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b2 : ¬ v 2 := u8x0 (d12424 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b8 : v 8 := u13x0 (d12438 v h) b509 b614 b2 (neg2 b62) b17 b34 (neg2 b36) (neg2 b20) b113 (neg2 b102) (neg2 b60) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b469 : ¬ v 469 := u2x0 h.g27.c2383 b287
  have b3 : ¬ v 3 := u9x0 (d12439 v h) b509 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b507 : v 507 := u19x0 (d12441 v h) b14 b23 b3 b469 b445 (neg2 b8) b509 (neg2 b317) b413 b414 b2 b17 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b24 : ¬ v 24 := u8x0 (d12433 v h) (neg2 b507) b411 (neg2 b8) b413 b414 (neg2 b36) (neg2 b20)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b559 : ¬ v 559 := u3x0 h.g33.c2880 (neg2 b381) b47
  exact u5x5 (d10172 v h) b47 (neg2 b359) (neg2 b89) b559 b560

theorem d12443 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 13 ∨ v 303 ∨ ¬ v 37 ∨ ¬ v 299 ∨ v 413 ∨ v 414 ∨ ¬ v 138 ∨ ¬ v 62 ∨ v 207 ∨ v 192 ∨ v 187 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  exact u15x15 (d12428 v h) (neg2 b37) b303 (neg2 b299) (neg2 b13) b301 b79 (neg2 b29) b208 b207 b192 b187 (neg2 b36) b194 (neg2 b60) (neg2 b69)

theorem d12444 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b17 : ¬ v 17 := u8x0 (d12273 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b62 : v 62 := u8x0 (d12365 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b2 : ¬ v 2 := u8x0 (d12424 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b614 : ¬ v 614 := u8x0 (d12437 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b509 : v 509 := u8x0 (d12442 v h) (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b99 : ¬ v 99 := u8x0 (d12267 v h) b207 (neg2 b92) b243 (neg2 b37) (neg2 b36) b242 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b8 : v 8 := u16x0 (d12443 v h) (neg2 b13) b303 (neg2 b37) (neg2 b299) b413 b414 (neg2 b138) (neg2 b62) b207 b192 b187 (neg2 b36) b194 (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b3 : ¬ v 3 := u13x3 (d12409 v h) (neg2 b8) (neg2 b37) (neg2 b40) b614 b253 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12445 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 62 ∨ v 257 ∨ v 544 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 85 ∨ v 8 ∨ v 509 ∨ v 341 ∨ ¬ v 614 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g4.c346 (neg2 b18) (neg2 b34) (neg2 b37)
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d12446 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 414 ∨ ¬ v 137 ∨ v 8 ∨ v 509 ∨ v 341 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b59 : ¬ v 59 := u14x0 (d12445 v h) b62 b257 b544 b33 (neg2 b34) (neg2 b85) b8 b509 b341 (neg2 b614) b258 (neg2 b18) (neg2 b73)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  exact u3x3 h.g22.c2011 (neg2 b369) (neg2 b93) b24

theorem d12447 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 34 ∨ v 414 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u14x0 (d12446 v h) (neg2 b17) (neg2 b34) b414 (neg2 b137) b8 b509 b341 (neg2 b614) b7 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b379 : ¬ v 379 := u10x2 (d11597 v h) b542 b508 b33 b373 b540 b9 b1 (neg2 b84) b539
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  exact u2x2 h.g29.c2532 b379 (neg2 b81)

theorem d12448 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 59 ∨ v 58 ∨ v 413 ∨ v 411 ∨ ¬ v 34 ∨ v 414 ∨ ¬ v 3 ∨ v 158 ∨ v 123 ∨ ¬ v 102 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b38 : ¬ v 38 := u6x2 (d10931 v h) b414 b411 (neg2 b544) (neg2 b34) b413
  have b33 : ¬ v 33 := u9x2 (d11837 v h) b413 b414 (neg2 b544) b411 b158 (neg2 b3) b159 (neg2 b59)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d12449 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 17 ∨ ¬ v 34 ∨ v 414 ∨ ¬ v 137 ∨ v 158 ∨ v 8 ∨ v 509 ∨ v 341 ∨ ¬ v 614 ∨ v 123 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b375 : ¬ v 375 := u5x2 (d10500 v h) b414 b413 (neg2 b137) (neg2 b69)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b544 : ¬ v 544 := u12x0 (d12448 v h) (neg2 b59) b58 b413 b411 (neg2 b34) b414 (neg2 b3) b158 b123 (neg2 b102) (neg2 b75)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b598 : ¬ v 598 := u3x0 h.g37.c3294 (neg2 b353) b11
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b33 : v 33 := u14x4 (d12445 v h) (neg2 b59) b62 b257 b544 (neg2 b34) (neg2 b85) b8 b509 b341 (neg2 b614) b258 (neg2 b18) (neg2 b73)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b596 : v 596 := u6x4 (d10242 v h) b7 (neg2 b293) (neg2 b98) b595 b598
  exact u3x3 h.g37.c3273 (neg2 b596) (neg2 b59) b1

theorem d12450 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 367 ∨ ¬ v 34 ∨ ¬ v 365 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 366 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b369 : v 369 := u6x5 (d10115 v h) b15 (neg2 b84) (neg2 b365) b367 b366
  exact u3x3 h.g22.c2011 (neg2 b369) (neg2 b93) b24

theorem d12451 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 540 ∨ v 508 ∨ ¬ v 34 ∨ ¬ v 137 ∨ v 509 ∨ v 486 ∨ ¬ v 365 ∨ ¬ v 94 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b40 : ¬ v 40 := u9x0 (d12450 v h) b367 (neg2 b34) (neg2 b365) (neg2 b2) (neg2 b93) (neg2 b18) b366 (neg2 b84)
  have b507 : v 507 := u5x4 (d10123 v h) b40 (neg2 b365) b509 b508
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b26 : ¬ v 26 := u9x2 (d12396 v h) (neg2 b24) b367 (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b293 : ¬ v 293 := u6x1 (d10128 v h) b7 b542 b540 b539 (neg2 b84)
  exact u2x2 h.g28.c2465 (neg2 b485) b293

theorem d12452 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 414 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b17 : ¬ v 17 := u13x0 (d12447 v h) (neg2 b34) b414 b8 b509 (neg2 b614) b7 (neg2 b2) b36 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b62 : v 62 := u19x0 (d12449 v h) b475 b17 (neg2 b34) b414 (neg2 b137) b158 b8 b509 b341 (neg2 b614) b123 b7 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b411 : ¬ v 411 := u15x0 (d12451 v h) b540 b508 (neg2 b34) (neg2 b137) b509 b486 (neg2 b365) (neg2 b94) b7 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d12453 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 544 ∨ v 90 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 85 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 94 ∨ v 36 ∨ ¬ v 93 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b32 : v 32 := u3x2 h.g22.c2012 (neg2 b369) (neg2 b94)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d12454 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 546 ∨ v 4 ∨ v 90 ∨ ¬ v 85 ∨ v 8 ∨ v 486 ∨ ¬ v 365 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  exact u9x9 (d12396 v h) (neg2 b24) b367 (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)

theorem d12455 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 62 ∨ ¬ v 17 ∨ v 286 ∨ v 508 ∨ v 414 ∨ v 8 ∨ v 509 ∨ v 486 ∨ ¬ v 614 ∨ ¬ v 208 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b588 : ¬ v 588 := u5x0 (d12372 v h) (neg2 b62) (neg2 b20) (neg2 b18) (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b411 : ¬ v 411 := u14x0 (d12454 v h) b546 b4 b90 (neg2 b85) b8 b486 (neg2 b365) (neg2 b94) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b285 : v 285 := u6x1 (d12178 v h) (neg2 b281) b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b587 : v 587 := u7x0 (d11529 v h) b588 (neg2 b96) (neg2 b40) (neg2 b37) (neg2 b365) (neg2 b347)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  exact u2x2 (d8460 v h) (neg2 b587) b41

theorem d12456 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 286 ∨ v 34 ∨ v 414 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b62 : v 62 := u13x0 (d12453 v h) b544 b90 (neg2 b17) b508 (neg2 b85) b8 b509 (neg2 b614) (neg2 b94) b36 (neg2 b93) b366
  have b507 : v 507 := u17x0 (d12455 v h) (neg2 b62) (neg2 b17) b286 b508 b414 b8 b509 b486 (neg2 b614) (neg2 b208) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b376 : ¬ v 376 := u3x1 h.g29.c2545 (neg2 b507) b34
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b425 : v 425 := u5x4 (d9911 v h) (neg2 b62) b376 b8 b426
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b26 : ¬ v 26 := u9x2 (d12396 v h) (neg2 b24) b367 (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  exact u5x5 (d9955 v h) (neg2 b60) b378 b485 b26 b486

theorem d12457 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 508 ∨ v 414 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b544 : v 544 := u6x3 (d10136 v h) b8 (neg2 b293) b546 b543 (neg2 b85)
  have b375 : ¬ v 375 := u5x2 (d10500 v h) b414 b413 (neg2 b137) (neg2 b69)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d12458 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 38 ∨ v 81 ∨ v 58 ∨ ¬ v 37 ∨ v 17 ∨ v 257 ∨ ¬ v 93 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d12459 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 347 ∨ ¬ v 62 ∨ v 17 ∨ v 257 ∨ v 34 ∨ v 414 ∨ v 158 ∨ v 8 ∨ v 486 ∨ ¬ v 365 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b24 : v 24 := u9x0 (d12458 v h) (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b26 : ¬ v 26 := u9x2 (d12396 v h) (neg2 b24) b367 (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b369 : v 369 := u6x5 (d10115 v h) b15 (neg2 b84) (neg2 b365) b367 b366
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b32 : v 32 := u3x2 h.g22.c2012 (neg2 b369) (neg2 b94)
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b29 : ¬ v 29 := u4x0 h.g5.c445 (neg2 b32) (neg2 b37) (neg2 b40)
  have b28 : ¬ v 28 := u4x2 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b32)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  exact u3x3 h.g35.c3119 (neg2 b582) (neg2 b347) b29

theorem d12460 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 62 ∨ v 17 ∨ v 286 ∨ v 34 ∨ v 414 ∨ ¬ v 137 ∨ v 158 ∨ v 8 ∨ v 509 ∨ v 486 ∨ ¬ v 614 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b588 : ¬ v 588 := u5x0 (d12372 v h) (neg2 b62) (neg2 b20) (neg2 b18) (neg2 b60)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b413 : v 413 := u21x0 (d12459 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b62) b17 b257 b34 b414 b158 b8 b486 (neg2 b365) (neg2 b94) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b84)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b285 : v 285 := u6x1 (d12178 v h) (neg2 b281) b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b26 : v 26 := u3x2 h.g15.c1368 (neg2 b285) (neg2 b94)
  have b587 : v 587 := u7x0 (d11529 v h) b588 (neg2 b96) (neg2 b40) (neg2 b37) (neg2 b365) (neg2 b347)
  have b78 : ¬ v 78 := u2x1 h.g36.c3166 (neg2 b587)
  have b58 : ¬ v 58 := u2x1 h.g36.c3165 (neg2 b587)
  have b83 : ¬ v 83 := u2x1 h.g36.c3171 (neg2 b587)
  have b81 : ¬ v 81 := u2x1 h.g36.c3169 (neg2 b587)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b24 : ¬ v 24 := u9x0 (d12396 v h) b367 (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  exact u9x9 (d12458 v h) b24 (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)

theorem d12461 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b34 : ¬ v 34 := u13x0 (d12452 v h) b414 b8 b509 (neg2 b614) b7 (neg2 b2) b36 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b17 : ¬ v 17 := u14x0 (d12456 v h) b286 b34 b414 b8 b509 (neg2 b614) (neg2 b2) b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b62 : v 62 := u12x0 (d12457 v h) b475 b508 b414 b8 b509 (neg2 b614) b7 (neg2 b2) b36 (neg2 b60) (neg2 b69)
  have b507 : v 507 := u20x0 (d12460 v h) (neg2 b62) b17 b286 b34 b414 (neg2 b137) b158 b8 b509 b486 (neg2 b614) (neg2 b94) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) b159 (neg2 b60) (neg2 b69)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b376 : ¬ v 376 := u3x1 h.g29.c2545 (neg2 b507) b34
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b425 : v 425 := u5x4 (d9911 v h) (neg2 b62) b376 b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b26 : v 26 := u5x3 (d9955 v h) (neg2 b60) b378 b485 b486
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b24 : ¬ v 24 := u9x0 (d12396 v h) b367 (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b16 : v 16 := u6x0 (d10113 v h) (neg2 b85) (neg2 b365) b367 b366 b369
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  exact u3x3 h.g29.c2550 (neg2 b507) (neg2 b382) b40

theorem d12462 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 414 ∨ ¬ v 137 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b367 : v 367 := u5x2 (d10112 v h) b90 (neg2 b365) b366 b369
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b475 : ¬ v 475 := u2x0 h.g27.c2417 (neg2 b83)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d12463 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 507 ∨ ¬ v 414 ∨ v 509 ∨ ¬ v 614 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d12465 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 81 ∨ ¬ v 63 ∨ v 374 ∨ v 476 ∨ ¬ v 378 ∨ v 475 ∨ ¬ v 137 ∨ ¬ v 365 ∨ v 248 ∨ v 7 ∨ ¬ v 57 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  exact u6x6 (d11017 v h) (neg2 b137) (neg2 b375) (neg2 b69) (neg2 b365) (neg2 b1) (neg2 b15)

theorem d12466 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 556 ∨ ¬ v 293 ∨ v 555 ∨ ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 365 ∨ v 36 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b558 : v 558 := u6x2 (d10164 v h) b36 (neg2 b293) b556 b555 (neg2 b88)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  exact u3x3 h.g33.c2865 (neg2 b558) (neg2 b365) b40

theorem d12467 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ ¬ v 414 ∨ v 8 ∨ v 509 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b555 : ¬ v 555 := u3x0 h.g32.c2837 (neg2 b378) b36
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b508 : v 508 := u5x0 (d12463 v h) b507 (neg2 b414) b509 (neg2 b614)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b9 : v 9 := u13x0 (d12465 v h) b81 (neg2 b63) b374 b476 (neg2 b378) b475 (neg2 b137) (neg2 b365) b248 b7 (neg2 b57) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b88 : ¬ v 88 := u9x0 (d12466 v h) b556 (neg2 b293) b555 (neg2 b16) (neg2 b3) (neg2 b365) b36 (neg2 b69)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  exact u6x6 (d10136 v h) b8 (neg2 b293) b546 b544 b543 (neg2 b85)

theorem d12468 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b414 : v 414 := u11x0 (d12461 v h) b8 b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  have b17 : ¬ v 17 := u11x0 (d12462 v h) (neg2 b414) (neg2 b137) b8 b509 (neg2 b614) b36 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b62 : v 62 := u13x0 (d12467 v h) b475 (neg2 b414) b8 b509 (neg2 b614) b7 (neg2 b2) b36 b258 (neg2 b18) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b507 : v 507 := u5x1 (d12463 v h) b508 (neg2 b414) b509 (neg2 b614)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b26 : ¬ v 26 := u9x2 (d12396 v h) (neg2 b24) b367 (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b485 : v 485 := u5x2 (d9955 v h) (neg2 b60) b378 b26 b486
  have b293 : ¬ v 293 := u6x1 (d10128 v h) b7 b542 b540 b539 (neg2 b84)
  exact u2x2 h.g28.c2465 (neg2 b485) b293

theorem d12469 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 62 ∨ ¬ v 34 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 208 ∨ ¬ v 2 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b367 : v 367 := u9x1 (d12450 v h) (neg2 b40) (neg2 b34) (neg2 b365) (neg2 b2) (neg2 b93) (neg2 b18) b366 (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b475 : ¬ v 475 := u2x0 h.g27.c2417 (neg2 b83)
  have b587 : ¬ v 587 := u2x0 h.g36.c3171 (neg2 b83)
  have b295 : ¬ v 295 := u3x0 h.g16.c1445 (neg2 b81) b36
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b588 : v 588 := u7x1 (d11529 v h) b587 (neg2 b96) (neg2 b40) (neg2 b37) (neg2 b365) (neg2 b347)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  exact u3x3 h.g36.c3182 (neg2 b588) (neg2 b60) b42

theorem d12470 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 508 ∨ v 62 ∨ ¬ v 34 ∨ ¬ v 8 ∨ v 482 ∨ ¬ v 614 ∨ ¬ v 94 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  exact u4x4 (d9756 v h) b62 b25 b481 b482

theorem d12471 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 445 ∨ v 576 ∨ v 548 ∨ ¬ v 477 ∨ ¬ v 27 ∨ v 575 ∨ v 547 ∨ ¬ v 365 ∨ ¬ v 93 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d12472 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 477 ∨ ¬ v 173 ∨ v 443 ∨ v 575 ∨ v 547 ∨ v 81 ∨ ¬ v 63 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 365 ∨ v 253 ∨ v 248 ∨ ¬ v 208 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b9 : v 9 := u13x0 (d12465 v h) b81 (neg2 b63) b374 b476 (neg2 b378) b475 (neg2 b137) (neg2 b365) b248 b7 (neg2 b57) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d12473 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 34 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : v 8 := u10x0 (d12468 v h) b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : v 508 := u14x0 (d12469 v h) b62 (neg2 b34) b509 (neg2 b614) (neg2 b208) (neg2 b2) b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b17 : ¬ v 17 := u12x0 (d12470 v h) (neg2 b508) b62 (neg2 b34) (neg2 b8) b482 (neg2 b614) (neg2 b94) b7 (neg2 b20) (neg2 b18) (neg2 b69)
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b137 : ¬ v 137 := u21x0 (d12472 v h) (neg2 b477) (neg2 b173) b443 b575 b547 b81 (neg2 b63) b476 (neg2 b378) (neg2 b8) (neg2 b365) b253 b248 (neg2 b208) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b80 : ¬ v 80 := u3x1 h.g16.c1444 (neg2 b295) b28
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b289 : v 289 := u7x4 (d10023 v h) b5 (neg2 b84) b292 b291 b288 (neg2 b287)
  have b79 : ¬ v 79 := u3x1 h.g16.c1398 (neg2 b289) b19
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d12474 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 373 ∨ v 540 ∨ v 508 ∨ ¬ v 34 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 366 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b367 : v 367 := u9x1 (d12450 v h) (neg2 b40) (neg2 b34) (neg2 b365) (neg2 b2) (neg2 b93) (neg2 b18) b366 (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b379 : ¬ v 379 := u10x2 (d11597 v h) b542 b508 b33 b373 b540 b9 b1 (neg2 b84) b539
  exact u2x2 h.g29.c2534 b379 (neg2 b83)

theorem d12475 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 17 ∨ v 373 ∨ v 540 ∨ ¬ v 34 ∨ ¬ v 365 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b367 : v 367 := u9x1 (d12450 v h) (neg2 b40) (neg2 b34) (neg2 b365) (neg2 b2) (neg2 b93) (neg2 b18) b366 (neg2 b84)
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b58 : ¬ v 58 := u3x1 h.g22.c1995 (neg2 b367) b15
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  exact u3x3 h.g23.c2061 (neg2 b374) (neg2 b305) b11

theorem d12476 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 66 ∨ ¬ v 507 ∨ ¬ v 173 ∨ v 540 ∨ v 612 ∨ v 508 ∨ ¬ v 34 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : ¬ v 411 := u15x0 (d12451 v h) b540 b508 (neg2 b34) (neg2 b137) b509 b486 (neg2 b365) (neg2 b94) b7 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b61 : ¬ v 61 := u10x9 (d9400 v h) (neg2 b2) (neg2 b94) (neg2 b20) b36 (neg2 b18) b612 (neg2 b60) (neg2 b24) (neg2 b507)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b6 : ¬ v 6 := u4x0 h.g3.c294 (neg2 b8) (neg2 b51) (neg2 b52)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : v 543 := u7x4 (d11607 v h) (neg2 b365) (neg2 b66) b411 b16 b4 (neg2 b85)
  exact u3x3 h.g31.c2713 (neg2 b543) (neg2 b377) b6

theorem d12477 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : v 8 := u10x0 (d12468 v h) b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b62 : v 62 := u11x0 (d12473 v h) (neg2 b34) b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b17 : ¬ v 17 := u12x0 (d12474 v h) b373 b540 b508 (neg2 b34) b509 (neg2 b614) (neg2 b2) (neg2 b93) (neg2 b18) b366 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b40 : ¬ v 40 := u11x0 (d12475 v h) b17 b373 b540 (neg2 b34) (neg2 b365) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b507 : v 507 := u5x4 (d10123 v h) b40 (neg2 b365) b509 b508
  have b382 : ¬ v 382 := u3x1 h.g29.c2550 (neg2 b507) b40
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b137 : ¬ v 137 := u18x0 (d12476 v h) (neg2 b66) (neg2 b507) (neg2 b173) b540 b612 b508 (neg2 b34) (neg2 b8) b509 (neg2 b614) (neg2 b2) b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b24 : ¬ v 24 := u9x0 (d12396 v h) b367 (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  exact u2x2 h.g27.c2394 (neg2 b473) b287

theorem d12478 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 347 ∨ ¬ v 365 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d12479 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 542 ∨ ¬ v 37 ∨ v 398 ∨ ¬ v 40 ∨ v 62 ∨ ¬ v 8 ∨ v 482 ∨ v 410 ∨ ¬ v 94 ∨ ¬ v 2 ∨ v 298 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 294 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  have b275 : ¬ v 275 := u2x1 h.g28.c2455 (neg2 b481)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12480 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 137 ∨ ¬ v 69 ∨ v 414 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b413 : v 413 := u5x1 (d10500 v h) b414 (neg2 b375) (neg2 b137) (neg2 b69)
  exact u4x4 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375) (neg2 b413)

theorem d12481 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 540 ∨ ¬ v 477 ∨ v 17 ∨ v 546 ∨ ¬ v 378 ∨ v 414 ∨ v 544 ∨ ¬ v 8 ∨ ¬ v 365 ∨ ¬ v 208 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b543 : v 543 := u5x3 (d10135 v h) b305 b546 b544 (neg2 b85)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b382 : ¬ v 382 := u3x1 h.g31.c2717 (neg2 b543) b16
  have b66 : ¬ v 66 := u3x1 h.g31.c2685 (neg2 b540) b15
  exact u2x2 h.g37.c3247 b382 b66

theorem d12482 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 414 ∨ v 508 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b542 : ¬ v 542 := u5x0 (d12478 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)
  have b17 : ¬ v 17 := u16x0 (d12479 v h) b542 (neg2 b37) b398 (neg2 b40) b62 (neg2 b8) b482 b410 (neg2 b94) (neg2 b2) b298 (neg2 b20) (neg2 b18) b294 (neg2 b69)
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b137 : ¬ v 137 := u17x0 (d12481 v h) (neg2 b540) (neg2 b477) b17 b546 (neg2 b378) b414 b544 (neg2 b8) (neg2 b365) (neg2 b208) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b75) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b61 : ¬ v 61 := u3x1 h.g31.c2681 (neg2 b540) b5
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b59 : v 59 := u9x0 (d10785 v h) (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b21 : ¬ v 21 := u4x0 h.g4.c361 (neg2 b24) (neg2 b37) (neg2 b40)
  exact u3x3 h.g35.c3078 (neg2 b578) (neg2 b347) b21

theorem d12483 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 382 ∨ v 576 ∨ ¬ v 39 ∨ v 413 ∨ v 59 ∨ ¬ v 92 ∨ v 3 ∨ v 1 ∨ v 540 ∨ v 414 ∨ v 508 ∨ v 572 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b578 : ¬ v 578 := u11x1 (d12419 v h) (neg2 b347) b572 (neg2 b8) b3 b413 b414 (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18)
  have b542 : ¬ v 542 := u5x0 (d12478 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b13 : ¬ v 13 := u4x0 h.g1.c112 (neg2 b15) (neg2 b39) (neg2 b40)
  have b575 : ¬ v 575 := u3x0 h.g35.c3055 (neg2 b382) b24
  have b311 : ¬ v 311 := u6x1 (d10131 v h) b13 b542 b540 b539 (neg2 b84)
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d12484 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 414 ∨ v 612 ∨ v 508 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b62 : v 62 := u14x0 (d12482 v h) b414 b508 (neg2 b8) b509 (neg2 b614) (neg2 b2) b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b59 : ¬ v 59 := u4x0 (d9757 v h) b25 b481 b482
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b413 : ¬ v 413 := u4x2 h.g41.c3771 (neg2 b138) (neg2 b208) (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b507 : v 507 := u21x0 (d12483 v h) (neg2 b382) b576 (neg2 b39) b413 b59 (neg2 b92) b3 b1 b540 b414 b508 b572 (neg2 b8) b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b84)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b24 : ¬ v 24 := u10x7 (d9400 v h) (neg2 b2) (neg2 b94) (neg2 b20) b36 (neg2 b18) b612 (neg2 b60) (neg2 b507) (neg2 b61)
  have b40 : v 40 := u3x2 h.g29.c2550 (neg2 b507) (neg2 b382)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b575 : ¬ v 575 := u3x0 h.g35.c3055 (neg2 b382) b24
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b15 : v 15 := u6x0 (d10115 v h) (neg2 b84) (neg2 b365) b367 b366 b369
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b13 : ¬ v 13 := u4x0 h.g1.c112 (neg2 b15) (neg2 b39) (neg2 b40)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  exact u2x2 h.g24.c2136 (neg2 b406) b55

theorem d12486 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 27 ∨ ¬ v 173 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b297 : v 297 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b28 : v 28 := u3x2 h.g16.c1458 (neg2 b297) (neg2 b94)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  exact u4x4 h.g5.c462 (neg2 b27) (neg2 b28) (neg2 b43) (neg2 b44)

theorem d12489 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 26 ∨ ¬ v 476 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d12490 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 37 ∨ v 398 ∨ ¬ v 40 ∨ ¬ v 379 ∨ v 576 ∨ ¬ v 444 ∨ v 17 ∨ ¬ v 365 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12491 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 379 ∨ v 576 ∨ ¬ v 444 ∨ ¬ v 26 ∨ v 17 ∨ v 373 ∨ v 508 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 366 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : v 24 := u10x0 (d12490 v h) (neg2 b37) b398 (neg2 b40) (neg2 b379) b576 (neg2 b444) b17 (neg2 b365) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b21 : ¬ v 21 := u4x0 h.g4.c361 (neg2 b24) (neg2 b37) (neg2 b40)
  have b367 : v 367 := u9x1 (d12396 v h) (neg2 b24) (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d12492 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 34 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b62 : v 62 := u14x0 (d12482 v h) b414 b508 (neg2 b8) b509 (neg2 b614) (neg2 b2) b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b17 : ¬ v 17 := u16x0 (d12484 v h) b414 b612 b508 (neg2 b8) b509 (neg2 b614) (neg2 b2) b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b507 : v 507 := u16x0 (d12491 v h) (neg2 b379) b576 (neg2 b444) (neg2 b26) b17 b373 b508 b509 (neg2 b614) (neg2 b94) (neg2 b2) (neg2 b93) (neg2 b18) b366 (neg2 b84)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b66 : ¬ v 66 := u5x2 (d9402 v h) b36 b34 (neg2 b507) (neg2 b444)
  have b24 : ¬ v 24 := u10x7 (d9400 v h) (neg2 b2) (neg2 b94) (neg2 b20) b36 (neg2 b18) b612 (neg2 b60) (neg2 b507) (neg2 b61)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b15 : v 15 := u6x0 (d10115 v h) (neg2 b84) (neg2 b365) b367 b366 b369
  have b40 : v 40 := u3x2 h.g29.c2550 (neg2 b507) (neg2 b382)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b56 : ¬ v 56 := u4x3 h.g6.c539 (neg2 b33) (neg2 b40) (neg2 b49)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b563 : ¬ v 563 := u3x0 h.g33.c2923 (neg2 b382) b56
  have b64 : ¬ v 64 := u5x0 (d9967 v h) b378 b30 b497 b498
  have b305 : ¬ v 305 := u6x1 (d10211 v h) b30 b582 b579 (neg2 b94) b580
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  exact u4x4 (d10175 v h) b305 (neg2 b90) b564 b563

theorem d12493 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b8 : v 8 := u10x0 (d12468 v h) b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u10x0 (d12477 v h) b509 (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : v 414 := u14x0 (d12492 v h) b34 (neg2 b8) b509 (neg2 b614) (neg2 b2) b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d12494 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 11 ∨ v 22 ∨ v 393 ∨ v 374 ∨ v 394 ∨ v 375 ∨ v 477 ∨ v 341 ∨ ¬ v 208 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  exact u3x3 h.g26.c2296 (neg2 b443) (neg2 b380) b22

theorem d12495 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 17 ∨ v 485 ∨ v 497 ∨ v 477 ∨ ¬ v 509 ∨ v 341 ∨ ¬ v 614 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b62 : v 62 := u11x0 (d12494 v h) b11 b22 b393 b374 b394 b375 b477 b341 (neg2 b208) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b378 : ¬ v 378 := u5x1 (d9719 v h) (neg2 b62) b393 b394 b7
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b26 : v 26 := u5x3 (d9955 v h) (neg2 b60) b378 b485 b486
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b30 : ¬ v 30 := u4x1 h.g5.c431 (neg2 b26) (neg2 b34) (neg2 b38)
  exact u5x5 (d9967 v h) (neg2 b64) b378 b30 b497 b498

theorem d12496 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 17 ∨ v 481 ∨ v 477 ∨ v 341 ∨ ¬ v 365 ∨ ¬ v 94 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b32 : v 32 := u3x2 h.g22.c2012 (neg2 b369) (neg2 b94)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d12497 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 62 ∨ v 425 ∨ v 413 ∨ v 426 ∨ v 414 ∨ ¬ v 17 ∨ v 485 ∨ v 486 ∨ ¬ v 365 ∨ ¬ v 208 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b24 : ¬ v 24 := u9x0 (d12396 v h) b367 (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  exact u3x3 h.g22.c2011 (neg2 b369) (neg2 b93) b24

theorem d12498 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 379 ∨ v 59 ∨ v 540 ∨ ¬ v 17 ∨ ¬ v 299 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b323 : ¬ v 323 := u9x3 (d10598 v h) (neg2 b2) b539 b540 (neg2 b84) (neg2 b17) (neg2 b21) (neg2 b299) (neg2 b18)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2112 (neg2 b398) b323

theorem d12499 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 509 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u14x0 (d12495 v h) (neg2 b17) b485 b497 b477 (neg2 b509) b341 (neg2 b614) (neg2 b208) b7 (neg2 b2) (neg2 b18) b124 (neg2 b60)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b62 : v 62 := u11x0 (d12496 v h) (neg2 b17) b481 b477 b341 (neg2 b365) (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b8 : v 8 := u16x0 (d12497 v h) (neg2 b62) b425 b413 b426 b414 (neg2 b17) b485 b486 (neg2 b365) (neg2 b208) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b475 : ¬ v 475 := u5x2 (d10504 v h) b413 b411 (neg2 b138) (neg2 b208)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b21 : ¬ v 21 := u9x0 (d12498 v h) (neg2 b379) b59 b540 (neg2 b17) (neg2 b299) (neg2 b2) (neg2 b18) (neg2 b84)
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  exact u2x2 h.g24.c2142 (neg2 b409) b275

theorem d12500 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 79 ∨ v 5 ∨ ¬ v 26 ∨ v 80 ∨ v 243 ∨ v 7 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d12501 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 13 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 192 ∨ ¬ v 2 ∨ v 194 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d12503 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 379 ∨ v 576 ∨ v 580 ∨ ¬ v 444 ∨ ¬ v 26 ∨ v 17 ∨ ¬ v 299 ∨ ¬ v 365 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b582 : v 582 := u6x2 (d10214 v h) (neg2 b299) b29 b579 (neg2 b94) b580
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  exact u3x3 h.g35.c3121 (neg2 b582) (neg2 b365) b32

theorem d12504 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b509 : v 509 := u9x0 (d12493 v h) (neg2 b614) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b17 : ¬ v 17 := u11x0 (d12499 v h) (neg2 b509) (neg2 b614) (neg2 b2) b36 (neg2 b20) (neg2 b93) (neg2 b18) b124 (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b24 : v 24 := u13x0 (d12503 v h) (neg2 b379) b576 b580 (neg2 b444) (neg2 b26) b17 (neg2 b299) (neg2 b365) (neg2 b94) (neg2 b2) (neg2 b93) (neg2 b18)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b367 : v 367 := u9x1 (d12396 v h) (neg2 b24) (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b29 : v 29 := u6x1 (d10214 v h) (neg2 b299) b582 b579 (neg2 b94) b580
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d12509 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 26 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ v 19 ∨ v 373 ∨ ¬ v 172 ∨ v 33 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ v 36 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b444 : ¬ v 444 := u4x3 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b374)
  have b443 : ¬ v 443 := u4x3 h.g40.c3600 (neg2 b69) (neg2 b172) (neg2 b374)
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b376 : v 376 := u11x0 (d5897 v h) (neg2 b86) b336 b288 b444 b292 b340 b339 b291 b443 b19
  exact u5x5 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26 b486

theorem d12510 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 259 ∨ v 88 ∨ ¬ v 17 ∨ v 95 ∨ ¬ v 2 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b249 : v 249 := u9x2 (d12177 v h) b95 b259 b81 (neg2 b18) b257 (neg2 b2) (neg2 b60) b247
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d12511 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 259 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ v 614 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b81 : v 81 := u13x0 (d12510 v h) (neg2 b3) (neg2 b6) (neg2 b5) b259 b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b37 : v 37 := u9x4 (d12207 v h) b614 b373 (neg2 b378) b7 b33 b612 b508 (neg2 b102)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b26 : v 26 := u16x1 (d12509 v h) b508 b340 b292 b339 b291 b19 b373 (neg2 b172) b33 (neg2 b378) b509 b7 b36 (neg2 b60) (neg2 b69)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b29 : ¬ v 29 := u4x1 h.g5.c430 (neg2 b26) (neg2 b34) (neg2 b37)
  exact u5x5 (d10362 v h) (neg2 b347) b29 b477 b476 b475

theorem d12512 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 393 ∨ v 33 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  exact u3x3 h.g29.c2553 (neg2 b508) (neg2 b59) b33

theorem d12513 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b173 : v 173 := u15x0 (d12511 v h) b259 (neg2 b34) b62 (neg2 b17) b509 b614 b7 (neg2 b2) b36 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u8x5 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) b33 (neg2 b34)
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b341 : ¬ v 341 := u7x0 (d12512 v h) b393 b33 (neg2 b378) b509 b7 b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  exact u5x5 (d11592 v h) (neg2 b89) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)

theorem d12514 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ v 19 ∨ v 373 ∨ ¬ v 172 ∨ v 33 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ v 7 ∨ v 36 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b26 : v 26 := u16x1 (d12509 v h) b508 b340 b292 b339 b291 b19 b373 (neg2 b172) b33 (neg2 b378) b509 b7 b36 (neg2 b60) (neg2 b69)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u2x2 h.g28.c2455 (neg2 b481) (neg2 b275)

theorem d12515 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 24 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b508 : v 508 := u17x0 (d12514 v h) b340 b292 b339 b291 b19 b373 (neg2 b172) b33 b62 (neg2 b17) b509 b7 b36 (neg2 b18) (neg2 b60) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d12516 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b24 : v 24 := u12x0 (d12513 v h) (neg2 b34) b62 (neg2 b17) b509 (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b173 : v 173 := u14x0 (d12515 v h) (neg2 b24) (neg2 b34) b62 (neg2 b17) b509 b7 (neg2 b2) b36 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u8x5 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) b33 (neg2 b34)
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b341 : ¬ v 341 := u7x0 (d12512 v h) b393 b33 (neg2 b378) b509 b7 b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  exact u6x6 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319 b321

theorem d12517 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b34 : ¬ v 34 := u11x0 (d12516 v h) b62 (neg2 b17) b509 (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b321 : v 321 := u5x4 (d10056 v h) b89 (neg2 b317) b318 b319
  have b24 : v 24 := u3x2 h.g18.c1639 (neg2 b321) (neg2 b93)
  have b32 : v 32 := u3x2 h.g18.c1640 (neg2 b321) (neg2 b94)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d12518 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 62 ∨ ¬ v 17 ∨ v 509 ∨ v 614 ∨ v 123 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b378 : ¬ v 378 := u5x1 (d9719 v h) (neg2 b62) b393 b394 b7
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b26 : v 26 := u5x3 (d9955 v h) (neg2 b60) b378 b485 b486
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c431 (neg2 b26) (neg2 b34) (neg2 b38)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b64 : ¬ v 64 := u5x0 (d9967 v h) b378 b30 b497 b498
  exact u2x2 h.g30.c2653 b380 b64

theorem d12519 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 321 ∨ v 24 ∨ v 413 ∨ v 34 ∨ ¬ v 317 ∨ v 508 ∨ ¬ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b319 : v 319 := u6x4 (d10060 v h) b24 (neg2 b86) (neg2 b317) b318 b321
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b82 : v 82 := u2x1 h.g18.c1621 (neg2 b319)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b507 : ¬ v 507 := u2x0 h.g29.c2542 (neg2 b82)
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d12520 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 321 ∨ ¬ v 317 ∨ ¬ v 17 ∨ ¬ v 94 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  exact u5x5 (d11592 v h) (neg2 b89) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)

theorem d12521 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 414 ∨ v 321 ∨ v 413 ∨ ¬ v 317 ∨ v 373 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 318 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b319 : v 319 := u5x3 (d10056 v h) b89 (neg2 b317) b318 b321
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  exact u2x2 h.g18.c1621 (neg2 b319) b82

theorem d12522 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 476 ∨ ¬ v 173 ∨ v 24 ∨ v 413 ∨ v 34 ∨ ¬ v 317 ∨ v 373 ∨ v 508 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 208 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b137 : ¬ v 137 := u10x0 (d12521 v h) b414 b321 b413 (neg2 b317) b373 (neg2 b17) (neg2 b18) b318 (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b578 : ¬ v 578 := u11x1 (d12419 v h) (neg2 b347) b572 (neg2 b8) b3 b413 b414 (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b575 : v 575 := u6x4 (d10205 v h) b24 (neg2 b317) b576 b578 (neg2 b93)
  exact u3x3 h.g35.c3055 (neg2 b575) (neg2 b382) b24

theorem d12523 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 173 ∨ v 24 ∨ v 413 ∨ v 34 ∨ ¬ v 317 ∨ v 373 ∨ v 508 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b507 : v 507 := u18x0 (d12522 v h) (neg2 b476) (neg2 b173) b24 b413 b34 (neg2 b317) b373 b508 (neg2 b17) b509 (neg2 b208) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b13 : v 13 := u10x0 (d12500 v h) b79 b5 (neg2 b26) b80 b243 b7 (neg2 b18) (neg2 b60) (neg2 b69)
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b382 : ¬ v 382 := u3x1 h.g29.c2550 (neg2 b507) b40
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  exact u2x2 h.g37.c3247 b382 b66

theorem d12524 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 413 ∨ v 34 ∨ v 477 ∨ ¬ v 317 ∨ ¬ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 2 ∨ v 346 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b173 : v 173 := u13x0 (d12519 v h) b321 b24 b413 b34 (neg2 b317) b508 (neg2 b62) (neg2 b17) b509 (neg2 b20) (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u8x0 (d12520 v h) b321 (neg2 b317) (neg2 b17) (neg2 b94) (neg2 b18) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u18x0 (d12523 v h) (neg2 b173) b24 b413 b34 (neg2 b317) b373 b508 (neg2 b17) b509 (neg2 b2) b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b345 : v 345 := u7x5 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b346
  have b97 : v 97 := u2x1 h.g20.c1826 (neg2 b345)
  have b28 : v 28 := u3x2 h.g20.c1830 (neg2 b345) (neg2 b94)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  exact u4x4 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b51) (neg2 b52)

theorem d12525 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 509 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b62 : v 62 := u10x0 (d12517 v h) (neg2 b17) b509 (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b34 : ¬ v 34 := u12x0 (d12518 v h) (neg2 b62) (neg2 b17) b509 b614 b123 b7 (neg2 b2) b36 (neg2 b18) (neg2 b102) (neg2 b60)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b24 : v 24 := u17x0 (d12524 v h) b413 b34 b477 (neg2 b317) (neg2 b62) (neg2 b17) b509 (neg2 b2) b346 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b374 : ¬ v 374 := u3x0 h.g23.c2063 (neg2 b317) b15
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b341 : ¬ v 341 := u3x1 h.g31.c2698 (neg2 b542) b7
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b26 : v 26 := u5x3 (d9955 v h) (neg2 b60) b378 b485 b486
  have b32 : v 32 := u5x2 (d9975 v h) (neg2 b66) b378 b505 b506
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d12526 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 114 ∨ ¬ v 34 ∨ v 62 ∨ v 297 ∨ v 475 ∨ v 17 ∨ v 509 ∨ v 614 ∨ v 7 ∨ v 36 ∨ v 113 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b64 : ¬ v 64 := u3x1 h.g39.c3442 (neg2 b612) b38
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  exact u6x6 (d10128 v h) b7 (neg2 b293) b542 b540 b539 (neg2 b84)

theorem d12527 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 508 ∨ ¬ v 34 ∨ v 248 ∨ ¬ v 2 ∨ v 258 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b21 : ¬ v 21 := u4x1 h.g4.c346 (neg2 b18) (neg2 b34) (neg2 b37)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  exact u9x9 (d10558 v h) (neg2 b40) b21 b9 b248 (neg2 b2) (neg2 b18) b258 (neg2 b612) (neg2 b34)

theorem d12528 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 542 ∨ v 612 ∨ ¬ v 508 ∨ v 114 ∨ ¬ v 34 ∨ v 17 ∨ v 614 ∨ ¬ v 2 ∨ v 113 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 73 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  exact u5x5 (d10272 v h) b38 (neg2 b305) b614 b612 (neg2 b102)

theorem d12529 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 34 ∨ v 62 ∨ v 297 ∨ v 475 ∨ v 17 ∨ v 509 ∨ v 614 ∨ v 248 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b508 : v 508 := u16x0 (d12526 v h) b114 (neg2 b34) b62 b297 b475 b17 b509 b614 b7 b36 b113 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b612 : ¬ v 612 := u7x0 (d12527 v h) (neg2 b508) (neg2 b34) b248 (neg2 b2) b258 (neg2 b18)
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b373 : ¬ v 373 := u14x0 (d12528 v h) b542 b612 (neg2 b508) b114 (neg2 b34) b17 b614 (neg2 b2) b113 (neg2 b18) (neg2 b102) (neg2 b73) (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d12530 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 15 ∨ ¬ v 34 ∨ v 62 ∨ v 475 ∨ ¬ v 173 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b33 : v 33 := u8x6 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) (neg2 b34)
  have b373 : ¬ v 373 := u3x0 h.g23.c2055 (neg2 b66) b15
  have b540 : ¬ v 540 := u3x0 h.g31.c2685 (neg2 b66) b15
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d12531 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ v 297 ∨ v 475 ∨ ¬ v 173 ∨ v 17 ∨ v 509 ∨ v 614 ∨ v 248 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b114 : v 114 := u17x0 (d12529 v h) (neg2 b34) b62 b297 b475 b17 b509 b614 b248 b7 (neg2 b2) b36 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b612 : ¬ v 612 := u10x0 (d12530 v h) b15 (neg2 b34) b62 b475 (neg2 b173) (neg2 b2) (neg2 b20) (neg2 b18) (neg2 b84)
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b374 : ¬ v 374 := u3x0 h.g23.c2063 (neg2 b317) b15
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b540 : v 540 := u6x3 (d10134 v h) b15 (neg2 b317) b542 b539 (neg2 b84)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d12532 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 297 ∨ v 475 ∨ ¬ v 173 ∨ v 17 ∨ v 509 ∨ v 614 ∨ v 248 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b34 : ¬ v 34 := u17x0 (d12531 v h) b62 b297 b475 (neg2 b173) b17 b509 b614 b248 (neg2 b2) b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d12534 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 173 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b97 : v 97 := u2x1 h.g20.c1826 (neg2 b345)
  have b28 : v 28 := u3x2 h.g20.c1830 (neg2 b345) (neg2 b94)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  exact u4x4 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b51) (neg2 b52)

theorem d12535 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 576 ∨ ¬ v 13 ∨ v 552 ∨ v 580 ∨ ¬ v 444 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 317 ∨ v 508 ∨ v 17 ∨ v 509 ∨ ¬ v 94 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b551 : ¬ v 551 := u3x0 h.g32.c2798 (neg2 b381) b31
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b554 : ¬ v 554 := u3x0 h.g32.c2823 (neg2 b359) b31
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b582 : v 582 := u6x2 (d10210 v h) b32 (neg2 b317) b579 (neg2 b94) b580
  have b87 : ¬ v 87 := u6x5 (d10154 v h) b32 (neg2 b317) b554 b552 b551
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b29 : v 29 := u3x2 h.g35.c3119 (neg2 b582) (neg2 b347)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d12536 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b17 : ¬ v 17 := u9x0 (d12525 v h) b509 (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : v 62 := u16x0 (d12532 v h) b297 b475 (neg2 b173) b17 b509 b614 b248 (neg2 b2) b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b13 : v 13 := u10x0 (d12500 v h) b79 b5 (neg2 b26) b80 b243 b7 (neg2 b18) (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b24 : v 24 := u19x0 (d12535 v h) b576 (neg2 b13) b552 b580 (neg2 b444) (neg2 b26) b80 (neg2 b317) b508 b17 b509 (neg2 b94) (neg2 b2) b36 (neg2 b93) (neg2 b18) b229 (neg2 b75)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b507 : ¬ v 507 := u10x8 (d9400 v h) (neg2 b2) (neg2 b94) (neg2 b20) b36 (neg2 b18) b612 (neg2 b60) (neg2 b24) (neg2 b61)
  have b374 : ¬ v 374 := u3x0 h.g23.c2063 (neg2 b317) b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b375 : v 375 := u5x3 (d10308 v h) b15 (neg2 b382) b374 b373
  have b582 : v 582 := u6x2 (d10210 v h) b32 (neg2 b317) b579 (neg2 b94) b580
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b29 : v 29 := u3x2 h.g35.c3119 (neg2 b582) (neg2 b347)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d12537 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 339 ∨ v 291 ∨ v 373 ∨ ¬ v 172 ∨ v 62 ∨ ¬ v 17 ∨ v 477 ∨ ¬ v 509 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b444 : ¬ v 444 := u4x3 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b375)
  have b443 : ¬ v 443 := u4x3 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b376 : v 376 := u11x0 (d5897 v h) (neg2 b86) b336 b288 b444 b292 b340 b339 b291 b443 b19
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u3x3 h.g27.c2419 (neg2 b475) (neg2 b376) b26

theorem d12538 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 317 ∨ v 62 ∨ ¬ v 17 ∨ v 481 ∨ v 477 ∨ ¬ v 94 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b321 : v 321 := u8x1 (d12520 v h) (neg2 b475) (neg2 b317) (neg2 b17) (neg2 b94) (neg2 b18) (neg2 b60) (neg2 b69)
  have b24 : v 24 := u3x2 h.g18.c1639 (neg2 b321) (neg2 b93)
  have b32 : v 32 := u3x2 h.g18.c1640 (neg2 b321) (neg2 b94)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d12539 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u8x0 (d12536 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b34 : ¬ v 34 := u15x0 (d12537 v h) b339 b291 b373 (neg2 b172) b62 (neg2 b17) b477 (neg2 b509) b7 (neg2 b2) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b341 : v 341 := u11x0 (d12538 v h) (neg2 b317) b62 (neg2 b17) b481 b477 (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  exact u5x5 (d10501 v h) b414 b413 (neg2 b374) (neg2 b69) (neg2 b137)

theorem d12540 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u10x0 (d12539 v h) b62 (neg2 b17) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u8x0 (d12536 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b612 : ¬ v 612 := u8x5 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) b33 (neg2 b34)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b341 : v 341 := u11x0 (d12538 v h) (neg2 b317) b62 (neg2 b17) b481 b477 (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b540 : v 540 := u6x3 (d10133 v h) b9 (neg2 b299) b542 b539 (neg2 b84)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d12541 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ v 542 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 317 ∨ v 539 ∨ ¬ v 299 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d12542 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u8x0 (d12536 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u10x0 (d12539 v h) b62 (neg2 b17) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b34 : ¬ v 34 := u10x0 (d12540 v h) b62 (neg2 b17) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b341 : v 341 := u11x0 (d12538 v h) (neg2 b317) b62 (neg2 b17) b481 b477 (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b540 : v 540 := u8x0 (d12541 v h) b542 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d12544 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 59 ∨ v 410 ∨ v 398 ∨ ¬ v 40 ∨ v 409 ∨ ¬ v 37 ∨ v 397 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b382 : v 382 := u2x0 h.g37.c3252 (neg2 b81)
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12545 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 410 ∨ v 398 ∨ ¬ v 40 ∨ v 409 ∨ ¬ v 37 ∨ ¬ v 17 ∨ v 397 ∨ v 95 ∨ ¬ v 2 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inl z))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b81 : ¬ v 81 := u8x0 (d12544 v h) b59 b410 b398 (neg2 b40) b409 (neg2 b37) b397
  have b259 : v 259 := u13x4 (d12510 v h) b81 (neg2 b3) (neg2 b6) (neg2 b5) b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d12546 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 317 ∨ ¬ v 299 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d12547 (v : Nat → Prop) (h : Inputs v) : v 321 ∨ v 319 ∨ v 79 ∨ ¬ v 27 ∨ v 341 ∨ ¬ v 40 ∨ ¬ v 317 ∨ ¬ v 17 ∨ v 477 ∨ v 7 ∨ ¬ v 2 ∨ v 36 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b321 : ¬ v 321 := fun z => rejected (Or.inl z)
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b475 : ¬ v 475 := u8x0 (d12520 v h) b321 (neg2 b317) (neg2 b17) (neg2 b94) (neg2 b18) (neg2 b60) (neg2 b69)
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b13 : v 13 := u10x0 (d12500 v h) b79 b5 (neg2 b26) b80 b243 b7 (neg2 b18) (neg2 b60) (neg2 b69)
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d12548 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u8x0 (d12536 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b62 : v 62 := u9x0 (d12542 v h) (neg2 b17) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b542 : v 542 := u8x1 (d12541 v h) b540 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b341 : ¬ v 341 := u3x1 h.g31.c2698 (neg2 b542) b7
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b173 : v 173 := u14x0 (d12545 v h) b410 b398 (neg2 b40) b409 (neg2 b37) (neg2 b17) b397 b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b374 : ¬ v 374 := u5x0 (d12546 v h) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299)
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b321 : v 321 := u16x0 (d12547 v h) b319 b79 (neg2 b27) b341 (neg2 b40) (neg2 b317) (neg2 b17) b477 b7 (neg2 b2) b36 (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b26 : v 26 := u5x3 (d9955 v h) (neg2 b60) b378 b485 b486
  have b24 : v 24 := u3x2 h.g18.c1639 (neg2 b321) (neg2 b93)
  have b32 : v 32 := u3x2 h.g18.c1640 (neg2 b321) (neg2 b94)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d12549 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ v 58 ∨ v 542 ∨ v 375 ∨ ¬ v 378 ∨ v 17 ∨ ¬ v 509 ∨ v 614 ∨ v 243 ∨ v 123 ∨ v 7 ∨ ¬ v 2 ∨ v 113 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b540 : v 540 := u8x0 (d12541 v h) b542 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b374 : ¬ v 374 := u5x0 (d12546 v h) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b33 : ¬ v 33 := u4x2 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b37)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d12550 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 345 ∨ v 17 ∨ v 477 ∨ ¬ v 509 ∨ v 614 ∨ v 243 ∨ v 123 ∨ ¬ v 2 ∨ v 346 ∨ ¬ v 20 ∨ v 113 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b612 : v 612 := u17x0 (d12549 v h) b58 b542 b375 (neg2 b378) b17 (neg2 b509) b614 b243 b123 b7 (neg2 b2) b113 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b15 : v 15 := u10x1 (d12530 v h) (neg2 b612) (neg2 b34) b62 b475 (neg2 b173) (neg2 b2) (neg2 b20) (neg2 b18) (neg2 b84)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b64 : ¬ v 64 := u3x1 h.g39.c3442 (neg2 b612) b38
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  exact u5x5 (d10127 v h) b305 b542 b540 b539 (neg2 b84)

theorem d12551 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 379 ∨ v 576 ∨ ¬ v 444 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 317 ∨ v 17 ∨ v 397 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12552 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b614 : ¬ v 614 := u8x0 (d12504 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u8x0 (d12536 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b17 : ¬ v 17 := u8x0 (d12548 v h) (neg2 b2) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b62 : v 62 := u17x0 (d12550 v h) b475 b345 b17 b477 (neg2 b509) b614 b243 b123 (neg2 b2) b346 (neg2 b20) b113 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b24 : v 24 := u10x0 (d12551 v h) (neg2 b379) b576 (neg2 b444) (neg2 b40) (neg2 b37) (neg2 b317) b17 b397 (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b21 : ¬ v 21 := u4x0 h.g4.c361 (neg2 b24) (neg2 b37) (neg2 b40)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  exact u5x5 (d9726 v h) b59 (neg2 b382) b409 b410 b15

theorem d12553 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 374 ∨ ¬ v 293 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 614 ∨ v 475 ∨ v 540 ∨ v 373 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d12554 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 259 ∨ v 5 ∨ v 374 ∨ v 507 ∨ ¬ v 614 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 373 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d12555 (v : Nat → Prop) (h : Inputs v) : v 259 ∨ v 62 ∨ ¬ v 614 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b259 : ¬ v 259 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  have b275 : ¬ v 275 := u2x1 h.g28.c2455 (neg2 b481)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b7 : v 7 := u10x0 (d12553 v h) b374 (neg2 b293) b476 (neg2 b378) (neg2 b614) b475 b540 b373 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b34 : ¬ v 34 := u15x0 (d12554 v h) b259 b5 b374 b507 (neg2 b614) (neg2 b17) b509 (neg2 b27) (neg2 b26) b373 b258 (neg2 b18) (neg2 b73) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b59 : ¬ v 59 := u4x0 (d9729 v h) b3 b418 b417
  have b542 : ¬ v 542 := u5x0 (d12478 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)
  have b81 : ¬ v 81 := u8x0 (d12544 v h) b59 b410 b398 (neg2 b40) b409 (neg2 b37) b397
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b22 : ¬ v 22 := u5x4 (d8566 v h) (neg2 b138) (neg2 b93) (neg2 b30) (neg2 b94)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b574 : v 574 := u7x1 (d11364 v h) (neg2 b305) b572 b4 b12 b434 (neg2 b92)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d12556 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 614 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  have b275 : ¬ v 275 := u2x1 h.g28.c2455 (neg2 b481)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b7 : v 7 := u10x0 (d12553 v h) b374 (neg2 b293) b476 (neg2 b378) (neg2 b614) b475 b540 b373 (neg2 b84)
  have b259 : v 259 := u11x0 (d12555 v h) b62 (neg2 b614) (neg2 b17) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b367 : v 367 := u6x3 (d10115 v h) b15 (neg2 b84) (neg2 b365) b366 b369
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  exact u4x4 (d10301 v h) (neg2 b83) b374 b375 b373

theorem d12559 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 78 ∨ v 80 ∨ v 7 ∨ ¬ v 27 ∨ v 2 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12561 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 382 ∨ v 508 ∨ ¬ v 365 ∨ v 509 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  exact u5x5 (d10123 v h) b40 (neg2 b365) b509 b508 b507

theorem d12562 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 580 ∨ ¬ v 365 ∨ v 3 ∨ v 25 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d12563 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 409 ∨ v 508 ∨ v 295 ∨ v 341 ∨ ¬ v 365 ∨ ¬ v 17 ∨ v 509 ∨ v 2 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b59 : ¬ v 59 := u4x0 (d9757 v h) b25 b481 b482
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b13 : v 13 := u8x0 (d12559 v h) b78 b80 b7 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d12564 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 259 ∨ v 374 ∨ v 580 ∨ v 343 ∨ v 295 ∨ v 341 ∨ ¬ v 365 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ v 253 ∨ v 373 ∨ v 36 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b88 : ¬ v 88 := u11x0 (d6435 v h) (neg2 b102) (neg2 b94) b36 b295 b343 b28 b342 b294 b475 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d12565 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 5 ∨ v 409 ∨ v 508 ∨ ¬ v 365 ∨ ¬ v 17 ∨ v 509 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b13 : ¬ v 13 := u4x0 h.g1.c112 (neg2 b15) (neg2 b39) (neg2 b40)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d12566 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b62 : v 62 := u10x0 (d12556 v h) (neg2 b614) (neg2 b17) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b275 : ¬ v 275 := u10x0 (d12562 v h) b580 (neg2 b365) b3 b25 b572 (neg2 b27) (neg2 b94) (neg2 b6) (neg2 b92)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b7 : v 7 := u15x0 (d12563 v h) b409 b508 b295 b341 (neg2 b365) (neg2 b17) b509 b2 b298 b36 (neg2 b20) b229 (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b476 : ¬ v 476 := u13x0 (d12565 v h) b5 b409 b508 (neg2 b365) (neg2 b17) b509 b2 b36 (neg2 b20) b229 (neg2 b60) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b259 : v 259 := u20x1 (d12564 v h) b476 b374 b580 b343 b295 b341 (neg2 b365) b25 (neg2 b27) (neg2 b8) (neg2 b94) (neg2 b6) b253 b373 b36 (neg2 b20) b258 (neg2 b102) (neg2 b60)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  exact u3x3 h.g35.c3121 (neg2 b582) (neg2 b365) b32

theorem d12567 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 7 ∨ v 62 ∨ v 614 ∨ v 25 ∨ ¬ v 17 ∨ v 297 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b466 : ¬ v 466 := u2x0 h.g27.c2376 (neg2 b353)
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b465 : v 465 := u5x4 (d9940 v h) b61 (neg2 b380) b22 b466
  exact u2x2 h.g27.c2374 (neg2 b465) b46

theorem d12568 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 62 ∨ v 614 ∨ v 25 ∨ ¬ v 17 ∨ v 509 ∨ v 297 ∨ v 28 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b341 : v 341 := u15x0 (d12567 v h) b7 b62 b614 b25 (neg2 b17) b297 (neg2 b27) (neg2 b26) b540 b373 b36 (neg2 b102) (neg2 b60) (neg2 b84)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u4x4 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d12569 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 5 ∨ v 1 ∨ v 614 ∨ v 411 ∨ v 25 ∨ ¬ v 208 ∨ v 540 ∨ v 373 ∨ ¬ v 138 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b444 : ¬ v 444 := u6x5 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b66)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d12570 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 614 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 208 ∨ v 540 ∨ v 373 ∨ ¬ v 138 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b7 : v 7 := u18x0 (d12568 v h) b62 b614 b25 (neg2 b17) b509 b297 b28 (neg2 b27) (neg2 b26) (neg2 b94) b540 b373 b36 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b477 : ¬ v 477 := u15x0 (d12569 v h) b5 b1 b614 b411 b25 (neg2 b208) b540 b373 (neg2 b138) b36 (neg2 b20) (neg2 b102) (neg2 b60) (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g31.c2697 (neg2 b542) b5
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d12572 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 317 ∨ v 580 ∨ v 3 ∨ v 25 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b32 : v 32 := u6x0 (d10210 v h) (neg2 b317) b582 b579 (neg2 b94) b580
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d12573 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 347 ∨ ¬ v 379 ∨ ¬ v 444 ∨ ¬ v 317 ∨ v 580 ∨ v 571 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b575 : v 575 := u18x14 (d12413 v h) b21 (neg2 b444) (neg2 b347) (neg2 b26) (neg2 b27) (neg2 b94) b580 b576 b572 (neg2 b8) b571 (neg2 b317) (neg2 b6) (neg2 b92) (neg2 b20) (neg2 b93) (neg2 b18)
  exact u3x3 h.g35.c3053 (neg2 b575) (neg2 b379) b21

theorem d12574 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 410 ∨ v 481 ∨ v 477 ∨ ¬ v 317 ∨ v 580 ∨ v 508 ∨ v 343 ∨ v 571 ∨ v 411 ∨ v 25 ∨ v 509 ∨ v 2 ∨ v 346 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inl z))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b59 : ¬ v 59 := u4x0 (d9757 v h) b25 b481 b482
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b13 : v 13 := u8x0 (d12559 v h) b78 b80 b7 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u17x0 (d12573 v h) (neg2 b347) (neg2 b379) (neg2 b444) (neg2 b317) b580 b571 b572 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) (neg2 b20) (neg2 b93) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b32 : v 32 := u6x0 (d10210 v h) (neg2 b317) b582 b579 (neg2 b94) b580
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d12575 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 7 ∨ v 375 ∨ v 477 ∨ ¬ v 317 ∨ v 580 ∨ v 508 ∨ v 343 ∨ v 295 ∨ v 25 ∨ v 509 ∨ v 28 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 373 ∨ v 36 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b88 : ¬ v 88 := u11x0 (d6435 v h) (neg2 b102) (neg2 b94) b36 b295 b343 b28 b342 b294 b475 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : v 507 := u5x4 (d10124 v h) b36 (neg2 b341) b509 b508
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b275 : ¬ v 275 := u5x1 (d10483 v h) b25 b582 (neg2 b94) b580
  have b32 : v 32 := u6x0 (d10210 v h) (neg2 b317) b582 b579 (neg2 b94) b580
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d12576 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 109 ∨ v 259 ∨ ¬ v 379 ∨ ¬ v 7 ∨ v 375 ∨ v 3 ∨ ¬ v 208 ∨ v 108 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b22 : ¬ v 22 := u5x4 (d11139 v h) (neg2 b208) (neg2 b12) (neg2 b92) (neg2 b93)
  exact u2x2 h.g14.c1229 (neg2 b257) b22

theorem d12577 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b614 : ¬ v 614 := u9x0 (d12566 v h) (neg2 b17) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u14x0 (d12570 v h) b614 (neg2 b17) b509 (neg2 b208) b540 b373 (neg2 b138) b36 (neg2 b20) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b323 : ¬ v 323 := u10x0 (d12572 v h) (neg2 b317) b580 b3 b25 b572 (neg2 b27) (neg2 b94) (neg2 b6) (neg2 b92)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b7 : v 7 := u21x0 (d12574 v h) b410 b481 b477 (neg2 b317) b580 b508 b343 b571 b411 b25 b509 b2 b346 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b476 : v 476 := u21x0 (d12575 v h) (neg2 b7) b375 b477 (neg2 b317) b580 b508 b343 b295 b25 b509 b28 (neg2 b26) (neg2 b94) b373 b36 (neg2 b20) b258 (neg2 b18) (neg2 b102) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b575 : ¬ v 575 := u3x0 h.g35.c3055 (neg2 b382) b24
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b374 : v 374 := u14x0 (d12576 v h) b109 b259 (neg2 b379) (neg2 b7) b375 b3 (neg2 b208) b108 (neg2 b92) b373 (neg2 b20) (neg2 b93) (neg2 b60)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u5x5 (d8566 v h) (neg2 b138) (neg2 b93) (neg2 b30) (neg2 b94) (neg2 b22)

theorem d12578 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 293 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 614 ∨ v 475 ∨ v 540 ∨ v 373 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  exact u10x10 (d12553 v h) b7 b374 (neg2 b293) b476 (neg2 b378) (neg2 b614) b475 b540 b373 (neg2 b84)

theorem d12579 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 542 ∨ ¬ v 40 ∨ v 227 ∨ v 24 ∨ v 374 ∨ v 5 ∨ ¬ v 365 ∨ v 575 ∨ v 19 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 93 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b80 : ¬ v 80 := u4x0 (d10295 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b15 : v 15 := u6x0 (d10115 v h) (neg2 b84) (neg2 b365) b367 b366 b369
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b13 : ¬ v 13 := u4x0 h.g1.c112 (neg2 b15) (neg2 b39) (neg2 b40)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  exact u6x6 (d10131 v h) b13 (neg2 b311) b542 b540 b539 (neg2 b84)

theorem d12580 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 227 ∨ v 24 ∨ v 374 ∨ v 5 ∨ v 507 ∨ ¬ v 614 ∨ v 575 ∨ v 509 ∨ v 19 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 93 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b542 : ¬ v 542 := u5x0 (d12478 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)
  have b375 : v 375 := u17x0 (d12579 v h) b542 (neg2 b40) b227 b24 b374 b5 (neg2 b365) b575 b19 b540 b373 b36 (neg2 b93) b229 (neg2 b60) (neg2 b84)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d12581 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 24 ∨ v 374 ∨ v 5 ∨ ¬ v 293 ∨ v 579 ∨ v 507 ∨ ¬ v 614 ∨ v 17 ∨ v 509 ∨ v 19 ∨ v 28 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b508 : v 508 := u17x0 (d12580 v h) b227 b24 b374 b5 b507 (neg2 b614) b575 b509 b19 b540 b373 b36 (neg2 b93) b229 (neg2 b60) (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b576 : v 576 := u6x2 (d10203 v h) b19 (neg2 b287) b578 b575 (neg2 b93)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  exact u3x3 h.g35.c3103 (neg2 b580) (neg2 b63) b29

theorem d12582 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 24 ∨ v 374 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 293 ∨ v 507 ∨ ¬ v 614 ∨ v 575 ∨ v 509 ∨ v 297 ∨ v 19 ∨ v 28 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b227 : v 227 := u17x1 (d12580 v h) b508 b24 b374 b5 b507 (neg2 b614) b575 b509 b19 b540 b373 b36 (neg2 b93) b229 (neg2 b60) (neg2 b84)
  have b87 : v 87 := u2x1 h.g12.c1103 (neg2 b227)
  have b88 : ¬ v 88 := u2x1 h.g12.c1104 (neg2 b227)
  have b295 : v 295 := u7x3 (d10029 v h) b28 (neg2 b87) b298 (neg2 b293) b297 b294
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b81 : ¬ v 81 := u3x1 h.g16.c1445 (neg2 b295) b36
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u3x3 h.g23.c2068 (neg2 b375) (neg2 b347) b9

theorem d12583 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 374 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 293 ∨ v 579 ∨ v 507 ∨ ¬ v 614 ∨ v 17 ∨ v 509 ∨ v 297 ∨ v 19 ∨ v 28 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b25 : v 25 := u23x0 (d12581 v h) b24 b374 b5 (neg2 b293) b579 b507 (neg2 b614) b17 b509 b19 b28 (neg2 b27) (neg2 b26) (neg2 b94) b540 b373 b36 (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b508 : v 508 := u22x0 (d12582 v h) b24 b374 b5 (neg2 b7) (neg2 b293) b507 (neg2 b614) b575 b509 b297 b19 b28 b540 b373 b298 b36 (neg2 b20) (neg2 b93) b229 (neg2 b60) (neg2 b84)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d12584 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 293 ∨ v 579 ∨ v 507 ∨ ¬ v 614 ∨ v 17 ∨ v 509 ∨ v 297 ∨ v 19 ∨ v 28 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b24 : v 24 := u26x0 (d12583 v h) b374 b5 (neg2 b7) (neg2 b293) b579 b507 (neg2 b614) b17 b509 b297 b19 b28 (neg2 b27) (neg2 b26) (neg2 b94) b540 b373 b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b367 : v 367 := u6x3 (d10115 v h) b15 (neg2 b84) (neg2 b365) b366 b369
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  exact u2x2 h.g22.c1994 (neg2 b367) (neg2 b66)

theorem d12585 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 614 ∨ v 17 ∨ v 509 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 173 ∨ ¬ v 92 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u9x0 (d12578 v h) (neg2 b293) b476 (neg2 b378) (neg2 b614) b475 b540 b373 (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b374 : v 374 := u25x0 (d12584 v h) b5 (neg2 b7) (neg2 b293) b579 b507 (neg2 b614) b17 b509 b297 b19 b28 (neg2 b27) (neg2 b26) (neg2 b94) b540 b373 b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b444 : v 444 := u6x2 (d10351 v h) b445 b443 (neg2 b477) (neg2 b208) (neg2 b173)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : v 576 := u10x1 (d12344 v h) (neg2 b275) b572 (neg2 b8) (neg2 b365) (neg2 b92) b3 b17 (neg2 b20) (neg2 b93)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d12586 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 13 ∨ v 576 ∨ ¬ v 444 ∨ v 80 ∨ v 552 ∨ v 580 ∨ v 508 ∨ ¬ v 614 ∨ v 192 ∨ v 17 ∨ v 509 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b227 : v 227 := u6x4 (d9868 v h) b80 (neg2 b75) b36 b229 b228
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b87 : v 87 := u2x1 h.g12.c1103 (neg2 b227)
  have b38 : v 38 := u2x1 h.g12.c1105 (neg2 b227)
  have b551 : ¬ v 551 := u3x0 h.g32.c2799 (neg2 b382) b32
  have b554 : ¬ v 554 := u3x0 h.g32.c2824 (neg2 b365) b32
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  exact u6x6 (d10211 v h) b30 (neg2 b305) b582 b579 (neg2 b94) b580

theorem d12587 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 382 ∨ v 369 ∨ v 16 ∨ ¬ v 13 ∨ v 78 ∨ ¬ v 365 ∨ v 373 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b85 : ¬ v 85 := u6x1 (d10113 v h) b16 (neg2 b365) b367 b366 b369
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d12588 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 24 ∨ ¬ v 13 ∨ v 576 ∨ v 78 ∨ ¬ v 614 ∨ v 17 ∨ v 540 ∨ ¬ v 93 ∨ v 159 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b1 : ¬ v 1 := u4x0 h.g1.c91 (neg2 b15) (neg2 b33) (neg2 b40)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : v 22 := u6x0 (d10202 v h) (neg2 b305) b576 b578 b575 (neg2 b93)
  exact u4x4 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38) (neg2 b40)

theorem d12589 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 614 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b17 : ¬ v 17 := u8x0 (d12577 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u18x0 (d12585 v h) (neg2 b614) b17 b509 (neg2 b26) (neg2 b208) (neg2 b173) (neg2 b92) b540 b373 b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b13 : v 13 := u8x0 (d12559 v h) b78 b80 b7 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b24 : v 24 := u18x0 (d12586 v h) (neg2 b13) b576 (neg2 b444) b80 b552 b580 b508 (neg2 b614) b192 b17 b509 (neg2 b27) (neg2 b94) b36 (neg2 b93) (neg2 b102) (neg2 b75)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  have b34 : ¬ v 34 := u4x2 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b40)
  have b375 : ¬ v 375 := u14x0 (d12588 v h) b34 (neg2 b40) (neg2 b24) (neg2 b13) b576 b78 (neg2 b614) b17 b540 (neg2 b93) b159 (neg2 b75) (neg2 b84)
  have b374 : v 374 := u13x1 (d12587 v h) b375 b34 (neg2 b40) (neg2 b382) b369 b16 (neg2 b13) b78 (neg2 b365) b373 b159 (neg2 b60)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u5x0 (d10483 v h) (neg2 b275) b582 (neg2 b94) b580
  have b3 : v 3 := u10x6 (d12344 v h) (neg2 b275) b576 b572 (neg2 b8) (neg2 b365) (neg2 b92) b17 (neg2 b20) (neg2 b93)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d12590 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 374 ∨ v 257 ∨ v 252 ∨ ¬ v 293 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 614 ∨ v 575 ∨ v 509 ∨ v 297 ∨ v 19 ∨ v 28 ∨ ¬ v 8 ∨ v 95 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b507 : v 507 := u22x6 (d12582 v h) b508 b24 b374 b5 (neg2 b7) (neg2 b293) (neg2 b614) b575 b509 b297 b19 b28 b540 b373 b298 b36 (neg2 b20) (neg2 b93) b229 (neg2 b60) (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u9x9 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)

theorem d12591 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 257 ∨ v 252 ∨ ¬ v 293 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 614 ∨ v 575 ∨ v 509 ∨ v 297 ∨ v 19 ∨ v 28 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ v 95 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b24 : v 24 := u25x0 (d12590 v h) b374 b257 b252 (neg2 b293) b5 (neg2 b7) (neg2 b62) (neg2 b614) b575 b509 b297 b19 b28 (neg2 b8) b95 b540 b373 b298 b36 (neg2 b20) (neg2 b93) b229 (neg2 b60) (neg2 b84)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b367 : v 367 := u6x3 (d10115 v h) b15 (neg2 b84) (neg2 b365) b366 b369
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  exact u2x2 h.g22.c1993 (neg2 b367) b83

theorem d12592 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 614 ∨ v 17 ∨ v 509 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 173 ∨ ¬ v 92 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b88 : ¬ v 88 := u11x0 (d6435 v h) (neg2 b102) (neg2 b94) b36 b295 b343 b28 b342 b294 b475 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b374 : v 374 := u27x0 (d12591 v h) b257 b252 (neg2 b293) b5 (neg2 b7) (neg2 b62) (neg2 b614) b575 b509 b297 b19 b28 (neg2 b26) (neg2 b8) (neg2 b94) b95 b540 b373 b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b444 : v 444 := u6x2 (d10351 v h) b445 b443 (neg2 b477) (neg2 b208) (neg2 b173)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : v 576 := u10x1 (d12344 v h) (neg2 b275) b572 (neg2 b8) (neg2 b365) (neg2 b92) b3 b17 (neg2 b20) (neg2 b93)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d12593 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 78 ∨ v 79 ∨ v 5 ∨ ¬ v 8 ∨ v 2 ∨ ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d12594 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u8x0 (d12577 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b62 : v 62 := u18x0 (d12585 v h) (neg2 b614) b17 b509 (neg2 b26) (neg2 b208) (neg2 b173) (neg2 b92) b540 b373 b298 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b7 : v 7 := u9x0 (d12589 v h) (neg2 b614) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b476 : v 476 := u19x0 (d12592 v h) (neg2 b7) (neg2 b62) (neg2 b614) b17 b509 (neg2 b26) (neg2 b208) (neg2 b173) (neg2 b92) b540 b373 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b13 : v 13 := u9x0 (d12593 v h) b78 b79 b5 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  have b24 : v 24 := u18x0 (d12586 v h) (neg2 b13) b576 (neg2 b444) b80 b552 b580 b508 (neg2 b614) b192 b17 b509 (neg2 b27) (neg2 b94) b36 (neg2 b93) (neg2 b102) (neg2 b75)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b374 : v 374 := u5x2 (d10308 v h) b15 (neg2 b382) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u5x0 (d10483 v h) (neg2 b275) b582 (neg2 b94) b580
  have b3 : v 3 := u10x6 (d12344 v h) (neg2 b275) b576 b572 (neg2 b8) (neg2 b365) (neg2 b92) b17 (neg2 b20) (neg2 b93)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d12595 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 378 ∨ v 476 ∨ v 7 ∨ v 614 ∨ v 475 ∨ v 17 ∨ v 297 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 138 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b444 : ¬ v 444 := u6x5 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b66)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b576 : v 576 := u7x1 (d12003 v h) (neg2 b323) b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u2x1 h.g26.c2329 (neg2 b449)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d12596 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 476 ∨ v 7 ∨ v 614 ∨ v 475 ∨ v 17 ∨ v 509 ∨ v 297 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 345 ∨ ¬ v 138 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b375 : ¬ v 375 := u20x0 (d12595 v h) (neg2 b378) b476 b7 b614 b475 b17 b297 b19 (neg2 b27) (neg2 b26) (neg2 b138) b2 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b376 : v 376 := u2x0 h.g24.c2156 (neg2 b83)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b576 : v 576 := u6x1 (d12004 v h) (neg2 b275) b444 b17 b19 (neg2 b93)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42) (neg2 b44)

theorem d12597 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 7 ∨ v 614 ∨ v 475 ∨ v 17 ∨ v 509 ∨ v 297 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 345 ∨ ¬ v 138 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b378 : ¬ v 378 := u21x0 (d12596 v h) b476 b7 b614 b475 b17 b509 b297 b19 (neg2 b27) (neg2 b26) b345 (neg2 b138) b2 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d12598 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 374 ∨ v 498 ∨ v 497 ∨ ¬ v 13 ∨ ¬ v 379 ∨ ¬ v 317 ∨ v 580 ∨ v 612 ∨ v 508 ∨ ¬ v 444 ∨ v 7 ∨ v 17 ∨ v 509 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 6 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b12 : ¬ v 12 := u5x1 (d11139 v h) (neg2 b208) (neg2 b92) (neg2 b93) (neg2 b22)
  have b64 : ¬ v 64 := u5x0 (d9967 v h) b378 b30 b497 b498
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b571 : ¬ v 571 := u3x0 h.g34.c3013 (neg2 b380) b12
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b347 : ¬ v 347 := u18x2 (d12413 v h) b21 (neg2 b444) (neg2 b26) (neg2 b27) (neg2 b94) b580 b576 b572 (neg2 b8) b571 (neg2 b317) (neg2 b6) (neg2 b92) b575 (neg2 b20) (neg2 b93) (neg2 b18)
  have b39 : ¬ v 39 := u13x7 (d12415 v h) b24 (neg2 b13) b21 (neg2 b61) b367 b319 b81 (neg2 b317) b612 (neg2 b93) (neg2 b60) (neg2 b84)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  exact u3x3 h.g29.c2549 (neg2 b507) (neg2 b381) b39

theorem d12599 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 382 ∨ ¬ v 24 ∨ v 374 ∨ ¬ v 13 ∨ ¬ v 317 ∨ v 63 ∨ v 580 ∨ v 508 ∨ ¬ v 444 ∨ v 575 ∨ v 509 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b571 : ¬ v 571 := u3x0 h.g34.c3014 (neg2 b382) b16
  have b537 : ¬ v 537 := u2x0 h.g30.c2647 (neg2 b317)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b21 : ¬ v 21 := u4x2 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b347 : ¬ v 347 := u18x2 (d12413 v h) b21 (neg2 b444) (neg2 b26) (neg2 b27) (neg2 b94) b580 b576 b572 (neg2 b8) b571 (neg2 b317) (neg2 b6) (neg2 b92) b575 (neg2 b20) (neg2 b93) (neg2 b18)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b40 : v 40 := u5x2 (d9996 v h) b63 (neg2 b382) b538 b537
  have b39 : v 39 := u3x2 h.g29.c2549 (neg2 b507) (neg2 b381)
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d12600 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 498 ∨ v 497 ∨ ¬ v 13 ∨ ¬ v 317 ∨ v 612 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 476 ∨ v 7 ∨ v 17 ∨ v 509 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 6 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inl z))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b24 : v 24 := u25x0 (d12598 v h) b374 b498 b497 (neg2 b13) (neg2 b379) (neg2 b317) b580 b612 b508 (neg2 b444) b7 b17 b509 (neg2 b27) (neg2 b26) (neg2 b208) (neg2 b6) (neg2 b92) b373 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b571 : ¬ v 571 := u3x0 h.g34.c3014 (neg2 b382) b16
  have b582 : v 582 := u6x2 (d10210 v h) b32 (neg2 b317) b579 (neg2 b94) b580
  have b574 : v 574 := u6x2 (d10194 v h) (neg2 b317) b16 b572 b571 (neg2 b92)
  have b375 : v 375 := u23x0 (d12599 v h) (neg2 b382) (neg2 b24) b374 (neg2 b13) (neg2 b317) b63 b580 b508 (neg2 b444) b575 b509 b572 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) b373 (neg2 b20) (neg2 b93) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u3x2 h.g35.c3115 (neg2 b582) (neg2 b323)
  have b3 : v 3 := u3x2 h.g34.c3033 (neg2 b574) (neg2 b323)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d12601 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 578 ∨ ¬ v 33 ∨ ¬ v 275 ∨ ¬ v 13 ∨ v 580 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 540 ∨ v 36 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  exact u4x4 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26) (neg2 b30)

theorem d12602 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b614 : ¬ v 614 := u8x0 (d12594 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12577 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b476 : v 476 := u20x0 (d12597 v h) b7 b614 b475 b17 b509 b297 b19 (neg2 b27) (neg2 b26) b345 (neg2 b138) b2 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b13 : v 13 := u8x0 (d12559 v h) b78 b80 b7 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b374 : v 374 := u23x0 (d12600 v h) b498 b497 (neg2 b13) (neg2 b317) b612 b508 (neg2 b444) (neg2 b476) b7 b17 b509 (neg2 b27) (neg2 b26) (neg2 b208) (neg2 b6) (neg2 b92) b373 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b25 : v 25 := u15x0 (d12601 v h) (neg2 b578) (neg2 b33) (neg2 b275) (neg2 b13) b580 b80 (neg2 b26) (neg2 b94) b540 b36 (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b12 : v 12 := u3x2 h.g34.c3038 (neg2 b574) (neg2 b353)
  exact u5x5 (d11139 v h) (neg2 b208) (neg2 b12) (neg2 b92) (neg2 b93) (neg2 b22)

theorem d12603 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 374 ∨ v 507 ∨ v 476 ∨ v 5 ∨ v 614 ∨ v 475 ∨ v 17 ∨ v 509 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d12604 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 507 ∨ v 476 ∨ v 5 ∨ v 614 ∨ v 475 ∨ v 17 ∨ v 509 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 540 ∨ v 373 ∨ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b508 : v 508 := u17x0 (d12603 v h) b374 b507 b476 b5 b614 b475 b17 b509 (neg2 b27) (neg2 b26) b540 b373 b36 (neg2 b102) (neg2 b60) (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x1 (d12003 v h) (neg2 b323) b444 b17 b575 b19 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d12605 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 445 ∨ v 481 ∨ v 62 ∨ v 476 ∨ v 614 ∨ v 443 ∨ ¬ v 208 ∨ ¬ v 138 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b444 : v 444 := u6x2 (d10351 v h) b445 b443 (neg2 b477) (neg2 b208) (neg2 b173)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  exact u6x6 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b66) (neg2 b444)

theorem d12606 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 476 ∨ v 5 ∨ v 614 ∨ v 17 ∨ v 509 ∨ ¬ v 208 ∨ v 540 ∨ v 373 ∨ ¬ v 138 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b374 : v 374 := u19x0 (d12604 v h) b507 b476 b5 b614 b475 b17 b509 b19 (neg2 b27) (neg2 b26) b540 b373 b36 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b341 : v 341 := u12x0 (d12605 v h) b445 b481 b62 b476 b614 b443 (neg2 b208) (neg2 b138) b36 (neg2 b20) (neg2 b102)
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b576 : v 576 := u6x1 (d12004 v h) (neg2 b275) b444 b17 b19 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b1 : v 1 := u5x2 (d8416 v h) (neg2 b275) b542 b540 (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d12607 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 14 ∨ v 23 ∨ ¬ v 39 ∨ ¬ v 13 ∨ ¬ v 49 ∨ ¬ v 507 ∨ v 409 ∨ v 17 ∨ ¬ v 138 ∨ v 36 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b40 : v 40 := u3x2 h.g29.c2550 (neg2 b507) (neg2 b382)
  have b15 : ¬ v 15 := u4x1 h.g1.c112 (neg2 b13) (neg2 b39) (neg2 b40)
  have b56 : ¬ v 56 := u4x3 h.g6.c539 (neg2 b33) (neg2 b40) (neg2 b49)
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  exact u2x2 h.g24.c2147 (neg2 b410) b56

theorem d12608 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ v 168 ∨ ¬ v 49 ∨ v 167 ∨ ¬ v 379 ∨ v 78 ∨ v 477 ∨ ¬ v 317 ∨ v 580 ∨ v 508 ∨ v 343 ∨ v 295 ∨ v 476 ∨ ¬ v 7 ∨ v 509 ∨ v 28 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ v 243 ∨ v 373 ∨ v 36 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b25 : v 25 := u21x9 (d12575 v h) b476 (neg2 b7) b375 b477 (neg2 b317) b580 b508 b343 b295 b509 b28 (neg2 b26) (neg2 b94) b373 b36 (neg2 b20) b258 (neg2 b18) (neg2 b102) (neg2 b60)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b50 : ¬ v 50 := u4x3 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  exact u2x2 h.g10.c861 (neg2 b169) b99

theorem d12609 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 444 ∨ v 1 ∨ v 5 ∨ v 17 ∨ v 540 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10129 v h) b5 (neg2 b287) b542 b540 b539 (neg2 b84)

theorem d12610 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b7 : v 7 := u8x0 (d12602 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b614 : ¬ v 614 := u8x0 (d12594 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12577 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b62 : v 62 := u17x0 (d12606 v h) b476 b5 b614 b17 b509 (neg2 b208) b540 b373 (neg2 b138) b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b87 : ¬ v 87 := u12x0 (d6618 v h) b298 b346 b28 b343 b295 b342 b294 b345 b297 b475 b476
  have b293 : ¬ v 293 := u5x1 (d10276 v h) b36 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : v 507 := u5x4 (d10124 v h) b36 (neg2 b341) b509 b508
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b167 : ¬ v 167 := u2x0 h.g10.c856 (neg2 b90)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b13 : v 13 := u9x0 (d12593 v h) b78 b79 b5 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b444 : ¬ v 444 := u12x0 (d12607 v h) b14 b23 (neg2 b39) (neg2 b13) (neg2 b49) (neg2 b507) b409 b17 (neg2 b138) b36 (neg2 b20)
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b25 : v 25 := u21x9 (d12575 v h) b476 (neg2 b7) b375 b477 (neg2 b317) b580 b508 b343 b295 b509 b28 (neg2 b26) (neg2 b94) b373 b36 (neg2 b20) b258 (neg2 b18) (neg2 b102) (neg2 b60)
  have b374 : v 374 := u29x1 (d12608 v h) b375 b168 (neg2 b49) b167 (neg2 b379) b78 b477 (neg2 b317) b580 b508 b343 b295 b476 (neg2 b7) b509 b28 (neg2 b26) (neg2 b8) (neg2 b94) b243 b373 b36 (neg2 b20) b258 (neg2 b18) (neg2 b102) (neg2 b60) b241
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b359 : ¬ v 359 := u5x0 (d10364 v h) b31 b477 b476 b475
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  exact u2x2 h.g34.c3032 (neg2 b574) b359

theorem d12611 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ ¬ v 382 ∨ ¬ v 13 ∨ ¬ v 317 ∨ v 63 ∨ v 580 ∨ v 612 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 7 ∨ v 575 ∨ v 509 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b24 : ¬ v 24 := u23x2 (d12599 v h) b375 (neg2 b382) b374 (neg2 b13) (neg2 b317) b63 b580 b508 (neg2 b444) b575 b509 b572 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) b373 (neg2 b20) (neg2 b93) (neg2 b18)
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b39 : ¬ v 39 := u13x7 (d12415 v h) b24 (neg2 b13) b21 (neg2 b61) b367 b319 b81 (neg2 b317) b612 (neg2 b93) (neg2 b60) (neg2 b84)
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  exact u3x3 h.g29.c2549 (neg2 b507) (neg2 b381) b39

theorem d12612 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 382 ∨ ¬ v 13 ∨ v 576 ∨ v 612 ∨ v 508 ∨ ¬ v 7 ∨ v 614 ∨ v 17 ∨ v 509 ∨ v 540 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b539 : ¬ v 539 := u3x0 h.g31.c2676 (neg2 b382) b15
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d12613 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b17 : ¬ v 17 := u8x0 (d12577 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b614 : ¬ v 614 := u8x0 (d12594 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u8x0 (d12602 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b476 : v 476 := u8x0 (d12610 v h) b509 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b13 : v 13 := u9x0 (d12593 v h) b78 b79 b5 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b323 : ¬ v 323 := u15x0 (d12612 v h) (neg2 b382) (neg2 b13) b576 b612 b508 (neg2 b7) b614 b17 b509 b540 (neg2 b20) (neg2 b93) (neg2 b102) (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b374 : v 374 := u25x1 (d12611 v h) b375 (neg2 b382) (neg2 b13) (neg2 b317) b63 b580 b612 b508 (neg2 b444) (neg2 b7) b575 b509 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) b373 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b571 : ¬ v 571 := u3x0 h.g34.c3014 (neg2 b382) b16
  have b25 : v 25 := u15x0 (d12601 v h) (neg2 b578) (neg2 b33) (neg2 b275) (neg2 b13) b580 b80 (neg2 b26) (neg2 b94) b540 b36 (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b574 : v 574 := u6x2 (d10194 v h) (neg2 b317) b16 b572 b571 (neg2 b92)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b9 : v 9 := u7x4 (d11599 v h) (neg2 b542) b508 (neg2 b379) b373 b1 b507
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d12614 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 252 ∨ v 81 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 138 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d12615 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 257 ∨ v 304 ∨ v 301 ∨ v 367 ∨ v 81 ∨ ¬ v 365 ∨ ¬ v 17 ∨ ¬ v 299 ∨ ¬ v 26 ∨ ¬ v 94 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  exact u7x7 (d10039 v h) b53 (neg2 b90) (neg2 b299) b301 b300 b303 b304

theorem d12616 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 13 ∨ ¬ v 614 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b509 : v 509 := u7x0 (d12613 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b538 : ¬ v 538 := u2x0 h.g30.c2650 (neg2 b365)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b62 : v 62 := u11x0 (d12496 v h) (neg2 b17) b481 b477 b341 (neg2 b365) (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b275 : ¬ v 275 := u10x0 (d12562 v h) b580 (neg2 b365) b3 b25 b572 (neg2 b27) (neg2 b94) (neg2 b6) (neg2 b92)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b59 : ¬ v 59 := u4x0 (d9757 v h) b25 b481 b482
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  have b48 : v 48 := u2x1 h.g30.c2648 (neg2 b537)
  have b558 : ¬ v 558 := u3x0 h.g33.c2865 (neg2 b365) b40
  have b555 : ¬ v 555 := u3x0 h.g32.c2840 (neg2 b382) b40
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b556 : ¬ v 556 := u3x0 h.g32.c2846 (neg2 b62) b36
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b45 : ¬ v 45 := u4x2 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b48)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b24 : v 24 := u15x0 (d12615 v h) b257 b304 b301 b367 b81 (neg2 b365) (neg2 b17) (neg2 b299) (neg2 b26) (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b41 : ¬ v 41 := u4x2 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b48)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  exact u5x5 (d10049 v h) b89 b316 b312 b313 (neg2 b311)

theorem d12617 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 580 ∨ v 3 ∨ v 25 ∨ ¬ v 299 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b29 : v 29 := u6x1 (d10214 v h) (neg2 b299) b582 b579 (neg2 b94) b580
  have b10 : v 10 := u6x0 (d10195 v h) (neg2 b299) b574 b572 b571 (neg2 b92)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12618 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b509 : v 509 := u7x0 (d12613 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b62 : v 62 := u11x0 (d12496 v h) (neg2 b17) b481 b477 b341 (neg2 b365) (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b323 : ¬ v 323 := u10x0 (d12617 v h) b580 b3 b25 (neg2 b299) b572 (neg2 b27) (neg2 b94) (neg2 b6) (neg2 b92)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b13 : ¬ v 13 := u10x1 (d12616 v h) b375 (neg2 b614) (neg2 b17) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u8x3 (d12559 v h) b13 b78 b80 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b5 : v 5 := u9x3 (d12593 v h) b13 b78 b79 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d12619 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 7 ∨ v 475 ∨ v 477 ∨ ¬ v 509 ∨ v 345 ∨ v 540 ∨ v 373 ∨ v 346 ∨ v 342 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d12620 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 614 ∨ v 3 ∨ v 25 ∨ ¬ v 509 ∨ v 572 ∨ v 2 ∨ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b476 : v 476 := u11x0 (d12619 v h) b7 b475 b477 (neg2 b509) b345 b540 b373 b346 b342 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b323 : ¬ v 323 := u10x0 (d12617 v h) b580 b3 b25 (neg2 b299) b572 (neg2 b27) (neg2 b94) (neg2 b6) (neg2 b92)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b13 : v 13 := u8x0 (d12559 v h) b78 b80 b7 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  exact u4x4 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37) (neg2 b39)

theorem d12621 (v : Nat → Prop) (h : Inputs v) : v 563 ∨ v 564 ∨ v 50 ∨ v 257 ∨ ¬ v 49 ∨ ¬ v 90 ∨ v 376 ∨ v 374 ∨ v 375 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 299 ∨ ¬ v 8 ∨ v 373 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b563 : ¬ v 563 := fun z => rejected (Or.inl z)
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b281 : ¬ v 281 := u5x0 (d10178 v h) b50 (neg2 b90) b564 b563
  have b53 : v 53 := u5x1 (d10181 v h) (neg2 b299) (neg2 b90) b564 b563
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b49) (neg2 b53)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b49)
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b442 : ¬ v 442 := u2x0 h.g26.c2273 b56
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  exact u5x5 (d9927 v h) (neg2 b66) b376 b442 b16 b441

theorem d12622 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 582 ∨ v 614 ∨ v 579 ∨ ¬ v 509 ∨ v 28 ∨ ¬ v 94 ∨ v 36 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b29 : v 29 := u6x1 (d10214 v h) (neg2 b299) b582 b579 (neg2 b94) b580
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b32 : v 32 := u6x0 (d10210 v h) (neg2 b317) b582 b579 (neg2 b94) b580
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d12623 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 563 ∨ v 50 ∨ ¬ v 49 ∨ v 375 ∨ ¬ v 341 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 299 ∨ ¬ v 8 ∨ v 345 ∨ v 2 ∨ v 346 ∨ v 36 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b564 : ¬ v 564 := u3x0 h.g33.c2927 (neg2 b60) b50
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b376 : ¬ v 376 := u5x0 (d10307 v h) b2 b374 b375 b373
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b88 : ¬ v 88 := u7x1 (d10090 v h) b36 b342 b343 (neg2 b341) b345 b346
  have b257 : v 257 := u17x3 (d12621 v h) b563 b564 b50 (neg2 b49) (neg2 b90) b376 b374 b375 (neg2 b7) (neg2 b17) (neg2 b299) (neg2 b8) b373 (neg2 b20) b258 (neg2 b73)
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d12624 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 7 ∨ v 614 ∨ v 227 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 509 ∨ v 28 ∨ ¬ v 8 ∨ ¬ v 94 ∨ v 345 ∨ ¬ v 92 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b62 : ¬ v 62 := u9x0 (d12622 v h) b582 b614 b579 (neg2 b509) b28 (neg2 b94) b36 (neg2 b102)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b563 : ¬ v 563 := u3x0 h.g33.c2920 (neg2 b378) b52
  have b374 : v 374 := u17x0 (d12623 v h) b563 b50 (neg2 b49) b375 (neg2 b341) (neg2 b7) (neg2 b17) (neg2 b299) (neg2 b8) b345 b2 b346 b36 (neg2 b20) b258 (neg2 b60)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  exact u4x4 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37) (neg2 b39)

theorem d12625 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u7x0 (d12613 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b614 : ¬ v 614 := u8x0 (d12618 v h) (neg2 b17) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u12x0 (d12620 v h) b614 b3 b25 (neg2 b509) b572 b2 b36 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : v 476 := u20x0 (d12624 v h) (neg2 b7) b614 b227 b25 (neg2 b17) (neg2 b509) b28 (neg2 b8) (neg2 b94) b345 (neg2 b92) b2 b36 (neg2 b20) b258 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b323 : ¬ v 323 := u10x0 (d12617 v h) b580 b3 b25 (neg2 b299) b572 (neg2 b27) (neg2 b94) (neg2 b6) (neg2 b92)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  exact u9x9 (d10785 v h) b59 (neg2 b382) b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397

theorem d12626 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 316 ∨ v 257 ∨ v 304 ∨ v 313 ∨ v 301 ∨ v 367 ∨ v 81 ∨ ¬ v 9 ∨ ¬ v 13 ∨ v 576 ∨ ¬ v 365 ∨ v 575 ∨ ¬ v 299 ∨ ¬ v 26 ∨ ¬ v 94 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b55 : v 55 := u6x0 (d10054 v h) (neg2 b90) b316 b312 b313 (neg2 b311)
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b53 : ¬ v 53 := u4x2 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b55)
  exact u7x7 (d10039 v h) b53 (neg2 b90) (neg2 b299) b301 b300 b303 b304

theorem d12627 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 15 ∨ ¬ v 382 ∨ v 313 ∨ v 301 ∨ v 367 ∨ v 81 ∨ ¬ v 9 ∨ ¬ v 13 ∨ v 576 ∨ v 63 ∨ v 556 ∨ ¬ v 62 ∨ ¬ v 365 ∨ v 575 ∨ ¬ v 299 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 243 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b538 : ¬ v 538 := u2x0 h.g30.c2650 (neg2 b365)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b555 : ¬ v 555 := u3x0 h.g32.c2838 (neg2 b379) b37
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  have b558 : ¬ v 558 := u3x0 h.g33.c2865 (neg2 b365) b40
  have b48 : v 48 := u2x1 h.g30.c2648 (neg2 b537)
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b47 : ¬ v 47 := u4x2 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b48)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b559 : ¬ v 559 := u3x0 h.g33.c2879 (neg2 b379) b45
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b24 : v 24 := u19x0 (d12626 v h) b316 b257 b304 b313 b301 b367 b81 (neg2 b9) (neg2 b13) b576 (neg2 b365) b575 (neg2 b299) (neg2 b26) (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60)
  have b21 : ¬ v 21 := u4x2 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b24)
  have b44 : ¬ v 44 := u4x2 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b48)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u5x5 (d10172 v h) b47 (neg2 b359) (neg2 b89) b559 b560

theorem d12628 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 576 ∨ ¬ v 614 ∨ v 575 ∨ ¬ v 509 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d12629 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 375 ∨ ¬ v 13 ∨ ¬ v 39 ∨ v 576 ∨ v 63 ∨ ¬ v 444 ∨ ¬ v 62 ∨ ¬ v 365 ∨ v 575 ∨ ¬ v 299 ∨ ¬ v 94 ∨ v 243 ∨ ¬ v 138 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b556 : ¬ v 556 := u3x0 h.g32.c2846 (neg2 b62) b36
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b376 : ¬ v 376 := u5x0 (d10307 v h) b2 b374 b375 b373
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b66 : ¬ v 66 := u6x4 (d9401 v h) (neg2 b138) (neg2 b20) b36 b411 (neg2 b444)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  exact u25x25 (d12627 v h) (neg2 b39) (neg2 b15) (neg2 b382) b313 b301 b367 b81 (neg2 b9) (neg2 b13) b576 b63 b556 (neg2 b62) (neg2 b365) b575 (neg2 b299) (neg2 b26) (neg2 b94) b243 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) b241

theorem d12630 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 13 ∨ v 576 ∨ v 580 ∨ v 80 ∨ ¬ v 365 ∨ v 17 ∨ ¬ v 509 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 ∨ v 540 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b3 : v 3 := u10x6 (d12344 v h) (neg2 b275) b576 b572 (neg2 b8) (neg2 b365) (neg2 b92) b17 (neg2 b20) (neg2 b93)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u15x15 (d12601 v h) b25 (neg2 b578) (neg2 b33) (neg2 b275) (neg2 b13) b580 b80 (neg2 b26) (neg2 b94) b540 b36 (neg2 b18) b229 (neg2 b75) (neg2 b69)

theorem d12631 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 379 ∨ v 576 ∨ v 580 ∨ v 17 ∨ ¬ v 299 ∨ v 572 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b582 : v 582 := u6x2 (d10214 v h) (neg2 b299) b29 b579 (neg2 b94) b580
  have b571 : ¬ v 571 := u3x0 h.g34.c3012 (neg2 b379) b10
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b25 : v 25 := u3x2 h.g35.c3115 (neg2 b582) (neg2 b323)
  have b3 : v 3 := u3x2 h.g34.c3033 (neg2 b574) (neg2 b323)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d12632 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 614 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b509 : v 509 := u7x0 (d12613 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u7x0 (d12625 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b323 : ¬ v 323 := u16x0 (d12631 v h) (neg2 b379) b576 b580 b17 (neg2 b299) b572 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) (neg2 b20) (neg2 b93) (neg2 b18)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b275 : ¬ v 275 := u23x0 (d12630 v h) (neg2 b13) b576 b580 b80 (neg2 b365) b17 (neg2 b509) b572 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) b540 b36 (neg2 b20) (neg2 b93) (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b374 : v 374 := u22x0 (d12629 v h) b375 (neg2 b13) (neg2 b39) b576 b63 (neg2 b444) (neg2 b62) (neg2 b365) b575 (neg2 b299) (neg2 b94) b243 (neg2 b138) b2 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) b241
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d12633 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b17 : ¬ v 17 := u7x0 (d12625 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b509 : v 509 := u7x0 (d12613 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b13 : ¬ v 13 := u8x0 (d12632 v h) (neg2 b614) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u8x3 (d12559 v h) b13 b78 b80 (neg2 b27) b2 (neg2 b60) (neg2 b69)
  have b5 : v 5 := u9x3 (d12593 v h) b13 b78 b79 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d12634 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 614 ∨ v 17 ∨ ¬ v 509 ∨ v 572 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 173 ∨ ¬ v 92 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b63 : ¬ v 63 := u5x0 (d12489 v h) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b323 : ¬ v 323 := u16x0 (d12631 v h) (neg2 b379) b576 b580 b17 (neg2 b299) b572 (neg2 b27) (neg2 b26) (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b92) (neg2 b20) (neg2 b93) (neg2 b18)
  have b24 : v 24 := u10x0 (d12551 v h) (neg2 b379) b576 (neg2 b444) (neg2 b40) (neg2 b37) (neg2 b317) b17 b397 (neg2 b93)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b382 : ¬ v 382 := u9x1 (d10785 v h) b59 b410 (neg2 b37) (neg2 b40) (neg2 b379) b398 b409 b397
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  exact u2x2 h.g37.c3247 b382 b66

theorem d12636 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 375 ∨ v 579 ∨ v 582 ∨ ¬ v 7 ∨ ¬ v 299 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b580 : v 580 := u6x5 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94)
  have b379 : ¬ v 379 := u5x4 (d10590 v h) b9 b375 b373 (neg2 b299)
  have b63 : ¬ v 63 := u3x1 h.g35.c3103 (neg2 b580) b29
  exact u2x2 h.g29.c2527 b379 b63

theorem d12637 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 21 ∨ ¬ v 378 ∨ v 526 ∨ ¬ v 7 ∨ v 197 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b13 : v 13 := u9x0 (d12593 v h) b78 b79 b5 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b44)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d12638 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 378 ∨ v 526 ∨ ¬ v 7 ∨ v 17 ∨ ¬ v 299 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b444 : ¬ v 444 := u11x0 (d12637 v h) b21 (neg2 b378) b526 (neg2 b7) b197 b2 b36 (neg2 b20) (neg2 b60) (neg2 b69)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b576 : v 576 := u6x2 (d10206 v h) b21 (neg2 b299) b578 b575 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43) (neg2 b44)

theorem d12639 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 7 ∨ v 476 ∨ v 17 ∨ v 477 ∨ ¬ v 299 ∨ v 2 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b21 : v 21 := u12x0 (d12638 v h) (neg2 b378) b526 (neg2 b7) b17 (neg2 b299) b2 b36 (neg2 b20) (neg2 b93) (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b375 : v 375 := u11x1 (d12636 v h) (neg2 b21) b579 b582 (neg2 b7) (neg2 b299) (neg2 b26) (neg2 b94) b373 (neg2 b20) (neg2 b18)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  exact u6x6 (d10195 v h) b10 (neg2 b299) b574 b572 b571 (neg2 b92)

theorem d12640 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12444 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b2 : ¬ v 2 := u7x0 (d12552 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b509 : v 509 := u7x0 (d12613 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b17 : ¬ v 17 := u7x0 (d12625 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b614 : ¬ v 614 := u7x0 (d12633 v h) (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u14x0 (d12634 v h) b614 b17 (neg2 b509) b572 (neg2 b26) (neg2 b208) (neg2 b173) (neg2 b92) b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b102)
  have b7 : v 7 := u11x1 (d12619 v h) b476 b475 b477 (neg2 b509) b345 b540 b373 b346 b342 (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b378 : ¬ v 378 := u13x0 (d12639 v h) (neg2 b7) b476 b17 b477 (neg2 b299) b2 b36 (neg2 b20) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b13 : v 13 := u9x0 (d12593 v h) b78 b79 b5 (neg2 b8) b2 (neg2 b20) (neg2 b60) (neg2 b69)
  have b87 : ¬ v 87 := u12x0 (d6618 v h) b298 b346 b28 b343 b295 b342 b294 b345 b297 b475 b476
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b9 : ¬ v 9 := u4x0 h.g1.c108 (neg2 b13) (neg2 b37) (neg2 b39)
  have b15 : ¬ v 15 := u4x1 h.g1.c112 (neg2 b13) (neg2 b39) (neg2 b40)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d12641 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 62 ∨ ¬ v 94 ∨ ¬ v 365 ∨ v 7 ∨ v 8 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u11x4 (d12496 v h) b62 (neg2 b17) b481 b477 (neg2 b365) (neg2 b94) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d12642 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 374 ∨ v 443 ∨ ¬ v 378 ∨ ¬ v 365 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b444 : ¬ v 444 := u4x3 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b375)
  have b445 : ¬ v 445 := u4x3 h.g40.c3604 (neg2 b69) (neg2 b172) (neg2 b375)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d12643 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 476 ∨ ¬ v 94 ∨ ¬ v 614 ∨ v 7 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b374 : ¬ v 374 := u12x0 (d12641 v h) b62 (neg2 b94) (neg2 b365) b7 b8 (neg2 b17) (neg2 b137) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u10x0 (d12642 v h) b374 b443 (neg2 b378) (neg2 b365) b7 (neg2 b2) (neg2 b18) (neg2 b75) (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b32 : ¬ v 32 := u4x1 h.g5.c445 (neg2 b29) (neg2 b37) (neg2 b40)
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b477 : v 477 := u5x2 (d10363 v h) b32 (neg2 b365) b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d12646 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 477 ∨ v 476 ∨ ¬ v 614 ∨ v 509 ∨ ¬ v 29 ∨ v 207 ∨ v 208 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d12647 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 94 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b62 : v 62 := u15x0 (d12643 v h) b476 (neg2 b94) (neg2 b614) b7 b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : v 475 := u9x0 (d12646 v h) b477 b476 (neg2 b614) b509 (neg2 b29) b207 b208 b206
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b86 : ¬ v 86 := u12x8 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 b443 b19 b27
  exact u2x2 h.g11.c951 (neg2 b187) b86

theorem d12648 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 614 ∨ v 7 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b476 : v 476 := u15x0 (d12647 v h) (neg2 b94) (neg2 b614) b7 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b367 : v 367 := u9x1 (d12396 v h) (neg2 b24) (neg2 b26) (neg2 b94) (neg2 b365) (neg2 b2) (neg2 b18) b366 (neg2 b84)
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b83 : v 83 := u2x1 h.g22.c1993 (neg2 b367)
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d12649 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 62 ∨ ¬ v 614 ∨ v 8 ∨ v 544 ∨ v 509 ∨ ¬ v 29 ∨ v 207 ∨ ¬ v 85 ∨ v 208 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b477 : v 477 := u9x1 (d12646 v h) b475 b476 (neg2 b614) b509 (neg2 b29) b207 b208 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  exact u6x6 (d10136 v h) b8 (neg2 b293) b546 b544 b543 (neg2 b85)

theorem d12650 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 614 ∨ v 7 ∨ v 339 ∨ v 291 ∨ v 19 ∨ ¬ v 6 ∨ v 8 ∨ v 544 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 208 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b173 : ¬ v 173 := u11x0 (d12649 v h) b62 (neg2 b614) b8 b544 b509 (neg2 b29) b207 (neg2 b85) b208 b206
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b374 : v 374 := u10x1 (d12642 v h) b173 b443 (neg2 b378) (neg2 b365) b7 (neg2 b2) (neg2 b18) (neg2 b75) (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b444 : ¬ v 444 := u4x3 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b374)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : v 475 := u9x0 (d12646 v h) b477 b476 (neg2 b614) b509 (neg2 b29) b207 b208 b206
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d12651 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 444 ∨ v 339 ∨ v 291 ∨ v 19 ∨ ¬ v 6 ∨ v 207 ∨ ¬ v 3 ∨ v 208 ∨ v 20 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b173 : ¬ v 173 := u5x1 (d12120 v h) (neg2 b475) b206 b208 b207
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b86 : ¬ v 86 := u12x3 (d5256 v h) b19 b339 b291 b444 b340 b292 b289 b337 b443 b336 b288
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d12652 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 7 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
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
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b94 : ¬ v 94 := u14x0 (d12648 v h) (neg2 b614) b7 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b62 : v 62 := u17x0 (d12650 v h) (neg2 b614) b7 b339 b291 b19 (neg2 b6) b8 b544 b509 (neg2 b137) (neg2 b2) b208 b20 (neg2 b18) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : ¬ v 475 := u12x0 (d12651 v h) b444 b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b476 : v 476 := u9x2 (d12646 v h) b475 b477 (neg2 b614) b509 (neg2 b29) b207 b208 b206
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d12653 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 373 ∨ ¬ v 172 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d12654 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 62 ∨ v 7 ∨ v 19 ∨ ¬ v 6 ∨ v 1 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b475 : ¬ v 475 := u12x0 (d12651 v h) b444 b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  have b23 : v 23 := u3x2 h.g32.c2766 (neg2 b548) (neg2 b65)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

end Cached8101.AsymSevenEight
