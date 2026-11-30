import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup33

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15936 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 267 ∨ ¬ v 44 ∨ ¬ v 299 ∨ v 414 ∨ v 413 ∨ ¬ v 102 ∨ v 268 ∨ v 614 ∨ v 586 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 411 ∨ v 242 ∨ ¬ v 76 ∨ ¬ v 33 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b81 : ¬ v 81 := u7x1 (d10534 v h) (neg2 b299) b37 b241 b614 b242 b586
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  exact u4x4 h.g3.c274 (neg2 b8) (neg2 b16) (neg2 b44) (neg2 b48)

theorem d15937 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 299 ∨ v 508 ∨ ¬ v 27 ∨ v 477 ∨ ¬ v 93 ∨ v 507 ∨ v 443 ∨ v 475 ∨ v 575 ∨ v 576 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  exact u5x5 (d10364 v h) (neg2 b359) b31 b477 b476 b475

theorem d15938 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 27 ∨ v 345 ∨ v 268 ∨ v 243 ∨ ¬ v 208 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 78 ∨ v 3 ∨ v 477 ∨ ¬ v 93 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b17 : v 17 := u13x0 (d15922 v h) (neg2 b20) b477 (neg2 b93) b177 (neg2 b58) b604 b576 b444 (neg2 b57) (neg2 b378) b59 b476
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b508 : ¬ v 508 := u23x0 (d15935 v h) b414 b413 b346 (neg2 b27) b345 b268 (neg2 b208) (neg2 b8) (neg2 b17) (neg2 b20) b3 b477 (neg2 b93) (neg2 b85) (neg2 b58) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b59 b476
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : v 21 := u13x0 (d15937 v h) (neg2 b299) b508 (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b267 : v 267 := u18x1 (d15936 v h) (neg2 b21) (neg2 b44) (neg2 b299) b414 b413 (neg2 b102) b268 b614 b586 (neg2 b8) (neg2 b17) (neg2 b20) b411 b242 (neg2 b76) (neg2 b33) b241
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b46 : v 46 := u2x1 h.g14.c1257 (neg2 b267)
  exact u4x4 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d15939 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b3 : ¬ v 3 := u9x0 (d15926 v h) b477 (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b20 : v 20 := u12x0 (d15932 v h) b3 b477 b207 (neg2 b93) (neg2 b58) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b17 : v 17 := u13x0 (d15922 v h) (neg2 b20) b477 (neg2 b93) b177 (neg2 b58) b604 b576 b444 (neg2 b57) (neg2 b378) b59 b476
  have b8 : v 8 := u10x1 (d15930 v h) (neg2 b20) b477 (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b414 : v 414 := u19x0 (d15938 v h) (neg2 b27) b345 b268 b243 (neg2 b208) (neg2 b8) (neg2 b20) b78 b3 b477 (neg2 b93) (neg2 b58) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b323 : ¬ v 323 := u3x1 h.g25.c2191 (neg2 b414) b3
  have b374 : ¬ v 374 := u6x1 (d15436 v h) (neg2 b329) (neg2 b60) (neg2 b58) b444 b18
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d15940 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 359 ∨ ¬ v 102 ∨ v 36 ∨ v 8 ∨ ¬ v 3 ∨ v 414 ∨ ¬ v 293 ∨ v 411 ∨ ¬ v 85 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  exact u3x3 h.g39.c3459 (neg2 b614) (neg2 b359) b39

theorem d15941 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 3 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 241 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b7 : v 7 := u3x2 h.g16.c1441 (neg2 b295) (neg2 b58)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b508 : ¬ v 508 := u13x0 (d15940 v h) (neg2 b359) (neg2 b102) b36 b8 (neg2 b3) b414 (neg2 b293) b411 (neg2 b85) (neg2 b60) (neg2 b378) (neg2 b33)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d15942 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ ¬ v 3 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ v 192 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 241 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b36 : v 36 := u16x0 (d15941 v h) (neg2 b20) b8 (neg2 b3) b414 (neg2 b477) (neg2 b173) (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b241 b59
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d15943 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 3 ∨ v 426 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ v 192 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b62 : ¬ v 62 := u5x0 (d9909 v h) (neg2 b378) b8 b426 b425
  have b20 : ¬ v 20 := u16x0 (d15942 v h) b8 (neg2 b3) b414 (neg2 b477) (neg2 b173) b192 (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b241 b59
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b509 : v 509 := u11x8 (d12705 v h) (neg2 b293) (neg2 b19) b508 b576 b444 b507 b443 b575 b20 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b6 : v 6 := u8x2 (d12669 v h) b62 b475 b8 b544 b4 (neg2 b85) b20
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u3x3 h.g31.c2741 (neg2 b546) (neg2 b359) b14

theorem d15944 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 426 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ v 192 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b8 : v 8 := u17x0 (d15943 v h) (neg2 b3) b426 b414 (neg2 b477) (neg2 b173) b192 (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b241 b59 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  exact u4x4 (d11251 v h) b17 (neg2 b445) (neg2 b578) (neg2 b58)

theorem d15945 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 486 ∨ ¬ v 41 ∨ v 297 ∨ ¬ v 578 ∨ ¬ v 102 ∨ v 345 ∨ ¬ v 208 ∨ ¬ v 20 ∨ v 8 ∨ v 78 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 85 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b375 : ¬ v 375 := u19x1 (d15544 v h) b8 b544 b78 (neg2 b578) (neg2 b293) b297 (neg2 b20) (neg2 b102) b345 (neg2 b208) (neg2 b85) (neg2 b34) (neg2 b58) (neg2 b77) b294 b342 b59 b476
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  exact u3x3 h.g28.c2435 (neg2 b477) (neg2 b275) b25

theorem d15946 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 78 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b7 : v 7 := u3x2 h.g16.c1441 (neg2 b295) (neg2 b58)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b343 : ¬ v 343 := u3x0 h.g20.c1818 (neg2 b82) b44
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b508 : ¬ v 508 := u19x0 (d15945 v h) b486 (neg2 b41) b297 (neg2 b578) (neg2 b102) b345 (neg2 b208) (neg2 b20) b8 b78 b414 (neg2 b477) (neg2 b85) (neg2 b58) (neg2 b60) (neg2 b33) b59 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d15947 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ v 3 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b36 : v 36 := u16x0 (d15946 v h) (neg2 b20) b8 b78 b414 (neg2 b477) (neg2 b173) (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b33) b241 b59 b476
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b280 : v 280 := u7x2 (d10011 v h) b3 (neg2 b85) b277 b276 b279 (neg2 b275)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  exact u4x4 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d15948 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 34 ∨ ¬ v 299 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 101 ∨ v 297 ∨ v 8 ∨ ¬ v 293 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 294 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b41 : ¬ v 41 := u4x2 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b42)
  exact u3x3 h.g7.c620 (neg2 b68) (neg2 b82) b41

theorem d15949 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b477 : v 477 := u8x0 (d15939 v h) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b3 : ¬ v 3 := u16x0 (d15944 v h) b426 b414 (neg2 b477) (neg2 b173) b192 (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b241 b59 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b20 : ¬ v 20 := u16x0 (d15947 v h) b8 b3 b414 (neg2 b477) (neg2 b173) (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b241 b59 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b509 : v 509 := u11x8 (d12705 v h) (neg2 b293) (neg2 b19) b508 b576 b444 b507 b443 b575 b20 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b323 : v 323 := u15x0 (d15948 v h) (neg2 b34) (neg2 b299) (neg2 b29) (neg2 b36) (neg2 b101) b297 b8 (neg2 b293) (neg2 b85) (neg2 b68) b294 (neg2 b378) (neg2 b33) b59
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b544 : v 544 := u6x1 (d13319 v h) b8 b546 (neg2 b293) (neg2 b378) (neg2 b85)
  have b64 : ¬ v 64 := u3x1 h.g39.c3442 (neg2 b612) b38
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d15950 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 359 ∨ v 36 ∨ ¬ v 293 ∨ ¬ v 173 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 381 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b470 : ¬ v 470 := u2x0 h.g27.c2387 (neg2 b359)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b41 : ¬ v 41 := u4x2 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b42)
  have b37 : ¬ v 37 := u4x1 h.g6.c514 (neg2 b34) (neg2 b42) (neg2 b45)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g6.c516 (neg2 b34) (neg2 b39) (neg2 b42)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  have b61 : ¬ v 61 := u6x3 (d15911 v h) (neg2 b508) (neg2 b25) (neg2 b173) (neg2 b33) b476
  exact u5x5 (d9944 v h) b61 (neg2 b381) b23 b470 b469

theorem d15951 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 17 ∨ v 413 ∨ ¬ v 578 ∨ ¬ v 287 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 414 ∨ ¬ v 293 ∨ ¬ v 173 ∨ v 543 ∨ ¬ v 379 ∨ ¬ v 376 ∨ v 411 ∨ ¬ v 381 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b335 : v 335 := u15x0 (d15950 v h) b21 (neg2 b508) (neg2 b17) (neg2 b359) b36 (neg2 b293) (neg2 b173) (neg2 b379) (neg2 b376) (neg2 b381) (neg2 b60) (neg2 b33) b18 b476
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  exact u3x3 h.g31.c2738 (neg2 b546) (neg2 b335) b6

theorem d15952 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b508 : ¬ v 508 := u20x0 (d15951 v h) (neg2 b17) b413 (neg2 b578) (neg2 b287) b36 (neg2 b20) (neg2 b8) b414 (neg2 b293) (neg2 b173) b543 (neg2 b379) (neg2 b376) b411 (neg2 b381) (neg2 b60) (neg2 b33) b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b49 : ¬ v 49 := u7x3 (d10839 v h) (neg2 b20) b63 b525 (neg2 b17) (neg2 b33) (neg2 b378)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b351 : v 351 := u7x5 (d10095 v h) b10 (neg2 b85) b352 (neg2 b347) b349 b348
  have b56 : ¬ v 56 := u4x3 h.g3.c302 (neg2 b8) (neg2 b16) (neg2 b52)
  have b97 : v 97 := u2x1 h.g21.c1871 (neg2 b351)
  have b592 : ¬ v 592 := u3x0 h.g37.c3229 (neg2 b66) b56
  exact u4x4 (d10231 v h) b311 (neg2 b97) b592 b591

theorem d15953 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u8x0 (d15949 v h) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b477 : v 477 := u8x0 (d15939 v h) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b3 : ¬ v 3 := u16x0 (d15944 v h) b426 b414 (neg2 b477) (neg2 b173) b192 (neg2 b85) (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) (neg2 b33) b241 b59 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b36 : v 36 := u10x0 (d15952 v h) (neg2 b20) (neg2 b8) (neg2 b477) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b18 b476
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b280 : v 280 := u7x2 (d10011 v h) b3 (neg2 b85) b277 b276 b279 (neg2 b275)
  have b100 : v 100 := u10x6 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b182 b6 b177
  exact u3x3 h.g15.c1329 (neg2 b280) (neg2 b100) b17

theorem d15954 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 36 ∨ v 194 ∨ v 184 ∨ v 179 ∨ ¬ v 8 ∨ ¬ v 477 ∨ ¬ v 93 ∨ v 192 ∨ v 177 ∨ v 182 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b7 : ¬ v 7 := u11x1 (d12697 v h) b79 (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d15955 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u4x0 (d15918 v h) b18 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b477 : v 477 := u8x0 (d15939 v h) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b8 : v 8 := u8x0 (d15949 v h) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b20 : ¬ v 20 := u8x0 (d15953 v h) (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b509 : v 509 := u11x8 (d12705 v h) (neg2 b293) (neg2 b19) b508 b576 b444 b507 b443 b575 b20 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b17 : v 17 := u17x0 (d15954 v h) (neg2 b36) b194 b184 b179 (neg2 b8) (neg2 b477) (neg2 b93) b192 b177 b182 (neg2 b68) b576 b444 (neg2 b60) (neg2 b378) b59
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  exact u4x4 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b50) (neg2 b52)

theorem d15956 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 17 ∨ v 36 ∨ ¬ v 86 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ ¬ v 44 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b508 : v 508 := u9x0 (d13513 v h) b33 b36 (neg2 b378) b7 b476 b475 b507 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d15957 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 36 ∨ v 173 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : ¬ v 2 := u12x0 (d15956 v h) b17 b36 (neg2 b86) (neg2 b20) b444 b33 (neg2 b44) b477 (neg2 b68) (neg2 b18) b476
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b329 : ¬ v 329 := u2x1 h.g23.c2080 (neg2 b386)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b325 : v 325 := u7x3 (d10065 v h) b17 (neg2 b86) b328 b324 b327 (neg2 b323)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b1 : v 1 := u3x2 h.g19.c1678 (neg2 b325) (neg2 b58)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b26 : ¬ v 26 := u4x1 h.g5.c477 (neg2 b25) (neg2 b49) (neg2 b50)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b580 : v 580 := u6x5 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b27 : v 27 := u3x2 h.g35.c3101 (neg2 b580) (neg2 b61)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d15958 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 430 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 379 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d15963 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 27 ∨ v 62 ∨ ¬ v 374 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 413 ∨ v 8 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  exact u10x10 (d13736 v h) (neg2 b27) (neg2 b2) b8 (neg2 b3) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) b60

theorem d15964 (v : Nat → Prop) (h : Inputs v) : v 552 ∨ v 554 ∨ ¬ v 87 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 281 ∨ v 551 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : ¬ v 552 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u5x0 (d10478 v h) (neg2 b275) b554 b552 (neg2 b87)
  have b26 : v 26 := u6x1 (d10157 v h) (neg2 b281) b554 b552 b551 (neg2 b87)
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d15965 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 37 ∨ ¬ v 275 ∨ v 62 ∨ ¬ v 74 ∨ ¬ v 374 ∨ ¬ v 3 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 444 ∨ v 8 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b287 : ¬ v 287 := u11x0 (d15963 v h) (neg2 b27) b62 (neg2 b374) (neg2 b3) (neg2 b2) (neg2 b17) (neg2 b413) b8 b60 (neg2 b18)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b552 : v 552 := u8x0 (d15964 v h) b554 (neg2 b87) (neg2 b275) (neg2 b17) (neg2 b281) b551 (neg2 b18)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b29 : v 29 := u3x2 h.g32.c2806 (neg2 b552) (neg2 b63)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b30 : ¬ v 30 := u4x1 h.g5.c443 (neg2 b29) (neg2 b37) (neg2 b38)
  have b498 : v 498 := u5x4 (d9964 v h) b62 (neg2 b380) b30 b497
  have b54 : v 54 := u2x1 h.g28.c2503 (neg2 b498)
  have b53 : ¬ v 53 := u4x2 h.g6.c555 (neg2 b37) (neg2 b38) (neg2 b54)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b21 : ¬ v 21 := u8x0 (d15958 v h) b430 (neg2 b3) (neg2 b17) (neg2 b20) (neg2 b44) (neg2 b379) b60
  exact u5x5 (d9937 v h) (neg2 b63) (neg2 b379) b21 b461 b462

theorem d15966 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 258 ∨ ¬ v 73 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 257 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 44 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b21 : ¬ v 21 := u8x0 (d15958 v h) b430 (neg2 b3) (neg2 b17) (neg2 b20) (neg2 b44) (neg2 b379) b60
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  exact u2x2 h.g25.c2270 (neg2 b441) b48

theorem d15967 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 40 ∨ ¬ v 66 ∨ ¬ v 37 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b32 : v 32 := u3x2 h.g35.c3105 (neg2 b580) (neg2 b66)
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d15968 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 36 ∨ v 173 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u12x0 (d15957 v h) b36 b173 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b80 : ¬ v 80 := u5x0 (d9043 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b508 : v 508 := u9x0 (d13513 v h) b33 b36 (neg2 b378) b7 b476 b475 b507 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b207 : ¬ v 207 := u18x0 (d15965 v h) (neg2 b37) (neg2 b275) b62 (neg2 b74) (neg2 b374) (neg2 b3) (neg2 b508) (neg2 b2) (neg2 b17) (neg2 b20) b444 b8 b477 (neg2 b58) b60 (neg2 b18) b476
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b329 : v 329 := u11x0 (d15966 v h) b258 (neg2 b73) (neg2 b3) (neg2 b17) b257 (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u5x0 (d15967 v h) (neg2 b40) (neg2 b66) (neg2 b37) (neg2 b63)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u5x5 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94) b580

theorem d15969 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 346 ∨ ¬ v 94 ∨ ¬ v 85 ∨ v 342 ∨ ¬ v 20 ∨ v 385 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  exact u7x7 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345 b346

theorem d15970 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 173 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b17 : v 17 := u12x0 (d15957 v h) b36 b173 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b137 : v 137 := u12x0 (d15968 v h) b36 b173 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b329 : ¬ v 329 := u13x0 (d15969 v h) b346 (neg2 b94) (neg2 b85) b342 (neg2 b20) b385 b8 b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b73 : ¬ v 73 := u11x2 (d15966 v h) b329 b258 (neg2 b3) (neg2 b17) b257 (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b64 : ¬ v 64 := u2x1 h.g10.c871 b73
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d15971 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 208 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 86 ∨ v 138 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b207 : v 207 := u6x4 (d10511 v h) b476 b475 (neg2 b508) b208 b206
  have b85 : ¬ v 85 := u3x1 h.g12.c1038 (neg2 b207) b8
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  exact u10x10 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)

theorem d15972 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 17 ∨ v 509 ∨ v 34 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ ¬ v 44 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b10 : ¬ v 10 := u12x9 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 b507 b476
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d15973 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 36 ∨ ¬ v 86 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  exact u10x10 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)

theorem d15974 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 173 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b36 : v 36 := u11x0 (d15970 v h) b173 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : v 508 := u12x0 (d15972 v h) b17 b509 b34 (neg2 b20) b444 b33 (neg2 b44) b477 (neg2 b58) b60 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u14x1 (d15971 v h) (neg2 b508) b17 (neg2 b36) (neg2 b86) b138 (neg2 b20) b444 b33 b8 b477 (neg2 b68) (neg2 b18) b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b2 : ¬ v 2 := u12x0 (d15973 v h) (neg2 b63) b17 (neg2 b36) (neg2 b86) (neg2 b20) b444 b33 b477 (neg2 b68) (neg2 b18) b476
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b285 : v 285 := u6x5 (d10014 v h) b89 (neg2 b281) b286 b283 b282
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b26 : v 26 := u3x2 h.g15.c1368 (neg2 b285) (neg2 b94)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b325 : v 325 := u7x3 (d10065 v h) b17 (neg2 b86) b328 b324 b327 (neg2 b323)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  exact u2x2 h.g19.c1676 (neg2 b325) b83

theorem d15975 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 17 ∨ v 257 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 44 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b258 : v 258 := u11x1 (d15966 v h) b329 (neg2 b73) (neg2 b3) (neg2 b17) b257 (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b44)
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  exact u2x2 h.g25.c2259 (neg2 b437) b47

theorem d15976 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 25 ∨ ¬ v 329 ∨ ¬ v 275 ∨ ¬ v 87 ∨ ¬ v 508 ∨ v 277 ∨ ¬ v 36 ∨ v 42 ∨ v 276 ∨ ¬ v 44 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  have b616 : ¬ v 616 := u3x0 h.g39.c3483 (neg2 b64) b46
  have b588 : ¬ v 588 := u3x0 h.g36.c3186 (neg2 b64) b46
  have b96 : ¬ v 96 := u5x2 (d10224 v h) b42 (neg2 b329) b587 b588
  have b103 : ¬ v 103 := u5x2 (d10285 v h) b42 (neg2 b329) b615 b616
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : v 280 := u7x2 (d10010 v h) (neg2 b87) b25 b277 b276 b279 (neg2 b275)
  exact u2x2 h.g15.c1326 (neg2 b280) b103

theorem d15977 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 36 ∨ v 257 ∨ v 138 ∨ ¬ v 20 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b276 : ¬ v 276 := u3x0 h.g15.c1302 (neg2 b75) b33
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b85 : ¬ v 85 := u3x1 h.g12.c1038 (neg2 b207) b8
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b329 : v 329 := u10x0 (d15975 v h) (neg2 b3) (neg2 b73) (neg2 b17) b257 (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b64 : ¬ v 64 := u12x0 (d15976 v h) b25 (neg2 b329) (neg2 b275) (neg2 b87) (neg2 b508) b277 (neg2 b36) b42 b276 (neg2 b44) (neg2 b58)
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  exact u8x8 (d15964 v h) b552 b554 (neg2 b87) (neg2 b275) (neg2 b17) (neg2 b281) b551 (neg2 b18)

theorem d15978 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 508 ∨ ¬ v 17 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 281 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b580 : ¬ v 580 := u5x0 (d15967 v h) (neg2 b40) (neg2 b66) (neg2 b37) (neg2 b63)
  exact u5x5 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94) b580

theorem d15979 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 36 ∨ v 257 ∨ v 138 ∨ ¬ v 20 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b207 : ¬ v 207 := u14x0 (d15977 v h) (neg2 b508) (neg2 b17) (neg2 b36) b257 b138 (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b329 : ¬ v 329 := u13x0 (d15978 v h) (neg2 b102) (neg2 b94) (neg2 b508) (neg2 b17) b34 (neg2 b20) (neg2 b281) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : ¬ v 3 := u10x1 (d15975 v h) b329 (neg2 b73) (neg2 b17) b257 (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15980 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b36 : v 36 := u11x0 (d15970 v h) b173 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b17 : v 17 := u11x0 (d15974 v h) b173 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b508 : ¬ v 508 := u13x0 (d15979 v h) (neg2 b17) (neg2 b36) b257 b138 (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b73 : ¬ v 73 := u10x2 (d15975 v h) b329 (neg2 b3) (neg2 b17) b257 (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b21 : ¬ v 21 := u8x0 (d15958 v h) b430 (neg2 b3) (neg2 b17) (neg2 b20) (neg2 b44) (neg2 b379) b60
  have b63 : ¬ v 63 := u2x1 h.g10.c870 b73
  exact u8x8 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)

theorem d15981 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 17 ∨ v 444 ∨ ¬ v 413 ∨ v 477 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u3x3 h.g24.c2184 (neg2 b413) (neg2 b287) b6

theorem d15982 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 63 ∨ ¬ v 27 ∨ v 17 ∨ ¬ v 93 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b576 : v 576 := u10x5 (d15528 v h) b17 (neg2 b275) b477 (neg2 b27) (neg2 b93) b444 b443 b475 b476
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d15983 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 328 ∨ v 138 ∨ ¬ v 27 ∨ v 327 ∨ v 17 ∨ v 444 ∨ v 324 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b3 : ¬ v 3 := u8x1 (d15981 v h) (neg2 b323) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u7x7 (d10068 v h) b3 (neg2 b85) b328 b325 b324 b327 (neg2 b323)

theorem d15984 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 17 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u10x0 (d15980 v h) (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b323 : ¬ v 323 := u13x0 (d15983 v h) b328 b138 (neg2 b27) b327 b17 b444 b324 b8 b477 (neg2 b68) b60 b476
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b63 : ¬ v 63 := u13x1 (d15982 v h) b323 (neg2 b27) b17 (neg2 b93) (neg2 b20) b444 (neg2 b425) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  exact u9x9 (d13513 v h) b508 b33 b36 (neg2 b378) b7 b476 b475 b507 b59

theorem d15985 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u10x0 (d15980 v h) (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b36 : v 36 := u11x0 (d15984 v h) b17 (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b508 : v 508 := u12x0 (d15972 v h) b17 b509 b34 (neg2 b20) b444 b33 (neg2 b44) b477 (neg2 b58) b60 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b323 : v 323 := u13x0 (d15982 v h) (neg2 b63) (neg2 b27) b17 (neg2 b93) (neg2 b20) b444 (neg2 b425) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  exact u13x13 (d15983 v h) (neg2 b323) b328 b138 (neg2 b27) b327 b17 b444 b324 b8 b477 (neg2 b68) b60 b476

theorem d15987 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 44 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b257 : v 257 := u10x4 (d15975 v h) b329 (neg2 b3) (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d15988 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 508 ∨ v 36 ∨ ¬ v 17 ∨ ¬ v 173 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 281 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b34 : v 34 := u13x5 (d15978 v h) (neg2 b329) (neg2 b102) (neg2 b94) (neg2 b508) (neg2 b17) (neg2 b20) (neg2 b281) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b612 : ¬ v 612 := u8x5 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) b33 (neg2 b34)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  exact u2x2 h.g23.c2098 (neg2 b393) b275

theorem d15989 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 36 ∨ ¬ v 17 ∨ ¬ v 173 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b329 : ¬ v 329 := u13x0 (d15988 v h) (neg2 b508) b36 (neg2 b17) (neg2 b173) (neg2 b20) b33 (neg2 b281) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : ¬ v 3 := u9x1 (d15987 v h) b329 (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15990 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 17 ∨ ¬ v 173 ∨ ¬ v 20 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b508 : ¬ v 508 := u12x0 (d15989 v h) b36 (neg2 b17) (neg2 b173) (neg2 b20) b33 (neg2 b425) b477 (neg2 b68) b60 (neg2 b18) b476
  have b7 : v 7 := u9x4 (d13513 v h) b508 b33 b36 (neg2 b378) b476 b475 b507 b59
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  exact u2x2 h.g20.c1811 (neg2 b343) b83

theorem d15991 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 34 ∨ ¬ v 17 ∨ ¬ v 173 ∨ ¬ v 20 ∨ v 444 ∨ v 81 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b329 : ¬ v 329 := u13x0 (d15978 v h) (neg2 b102) (neg2 b94) (neg2 b508) (neg2 b17) b34 (neg2 b20) (neg2 b281) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : ¬ v 3 := u9x1 (d15987 v h) b329 (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15992 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b173 : v 173 := u10x0 (d15980 v h) (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b17 : v 17 := u10x0 (d15985 v h) (neg2 b20) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b36 : v 36 := u11x0 (d15990 v h) (neg2 b17) (neg2 b173) (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b508 : ¬ v 508 := u13x0 (d15991 v h) b34 (neg2 b17) (neg2 b173) (neg2 b20) b444 b81 (neg2 b425) b477 (neg2 b68) b60 (neg2 b18) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b73 : ¬ v 73 := u9x2 (d15987 v h) b329 (neg2 b3) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b21 : ¬ v 21 := u8x0 (d15958 v h) b430 (neg2 b3) (neg2 b17) (neg2 b20) (neg2 b44) (neg2 b379) b60
  have b63 : ¬ v 63 := u2x1 h.g10.c870 b73
  exact u8x8 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)

theorem d15993 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 346 ∨ v 62 ∨ v 328 ∨ v 288 ∨ ¬ v 208 ∨ ¬ v 172 ∨ v 17 ∨ v 20 ∨ v 444 ∨ v 324 ∨ v 489 ∨ ¬ v 413 ∨ ¬ v 44 ∨ v 477 ∨ ¬ v 68 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b342 : ¬ v 342 := u3x0 h.g20.c1807 (neg2 b73) b20
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : ¬ v 27 := u8x2 (d15981 v h) (neg2 b323) (neg2 b3) b17 b444 (neg2 b413) b477 b476
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b490 : v 490 := u5x2 (d9956 v h) b62 (neg2 b377) b27 b489
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b345 : v 345 := u7x5 (d10087 v h) b20 (neg2 b86) b342 b343 (neg2 b341) b346
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b28 : v 28 := u3x2 h.g20.c1830 (neg2 b345) (neg2 b94)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b41 : ¬ v 41 := u4x2 h.g5.c451 (neg2 b25) (neg2 b28) (neg2 b44)
  have b43 : ¬ v 43 := u4x0 h.g6.c574 (neg2 b44) (neg2 b51) (neg2 b52)
  have b5 : ¬ v 5 := u4x0 h.g1.c154 (neg2 b7) (neg2 b51) (neg2 b52)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b89 : ¬ v 89 := u3x1 h.g10.c903 (neg2 b172) b43
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b292 : v 292 := u6x1 (d10021 v h) b89 b291 b289 b288 (neg2 b287)
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  exact u4x4 (d10468 v h) b41 (neg2 b323) (neg2 b103) b616

theorem d15994 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 328 ∨ ¬ v 102 ∨ ¬ v 208 ∨ ¬ v 508 ∨ ¬ v 172 ∨ v 17 ∨ v 20 ∨ v 444 ∨ v 324 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b342 : ¬ v 342 := u3x0 h.g20.c1807 (neg2 b73) b20
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b3 : ¬ v 3 := u17x0 (d15993 v h) b346 b62 b328 b288 (neg2 b208) (neg2 b172) b17 b20 b444 b324 b489 (neg2 b413) (neg2 b44) b477 (neg2 b68) b476
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  exact u4x4 h.g6.c563 (neg2 b41) (neg2 b44) (neg2 b49) (neg2 b52)

theorem d15996 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ ¬ v 36 ∨ ¬ v 102 ∨ v 614 ∨ ¬ v 7 ∨ ¬ v 287 ∨ ¬ v 281 ∨ ¬ v 68 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  exact u4x4 h.g6.c540 (neg2 b34) (neg2 b35) (neg2 b50) (neg2 b51)

theorem d15997 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 172 ∨ v 17 ∨ v 20 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b36 : v 36 := u15x0 (d15994 v h) b328 (neg2 b102) (neg2 b208) (neg2 b508) (neg2 b172) b17 b20 b444 b324 b8 b477 (neg2 b68) b60 b476
  have b612 : v 612 := u9x0 (d15996 v h) (neg2 b36) (neg2 b102) b614 (neg2 b7) (neg2 b287) (neg2 b281) (neg2 b68) (neg2 b376)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b9 : ¬ v 9 := u4x1 h.g1.c103 (neg2 b7) (neg2 b36) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b56 : v 56 := u2x1 h.g24.c2147 (neg2 b410)
  exact u4x4 (d9472 v h) (neg2 b56) (neg2 b508) (neg2 b53) (neg2 b612)

theorem d15998 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 17 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : ¬ v 20 := u9x0 (d15992 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u11x0 (d15997 v h) (neg2 b172) b17 b20 b444 b33 b8 b477 (neg2 b68) b60 b476
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b544 : v 544 := u10x0 (d15565 v h) (neg2 b85) (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b16 : v 16 := u3x2 h.g31.c2726 (neg2 b544) (neg2 b66)
  have b24 : v 24 := u3x2 h.g32.c2767 (neg2 b548) (neg2 b66)
  exact u4x4 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21) (neg2 b24)

theorem d15999 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : ¬ v 20 := u9x0 (d15992 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b173 : v 173 := u10x0 (d15998 v h) b17 b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  exact u4x4 (d10463 v h) (neg2 b323) b33 b509 b508

theorem d16000 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 62 ∨ ¬ v 63 ∨ ¬ v 17 ∨ v 20 ∨ v 444 ∨ ¬ v 425 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16001 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ ¬ v 86 ∨ v 550 ∨ ¬ v 445 ∨ v 20 ∨ v 444 ∨ ¬ v 413 ∨ ¬ v 58 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b19 : v 19 := u9x8 (d6282 v h) b548 b444 b475 (neg2 b86) b547 b443 b20 b476
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d16002 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 548 ∨ ¬ v 17 ∨ v 20 ∨ v 444 ∨ ¬ v 425 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  exact u10x10 (d16000 v h) (neg2 b21) b62 (neg2 b63) (neg2 b17) b20 b444 (neg2 b425) (neg2 b58) (neg2 b376) (neg2 b18)

theorem d16003 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 62 ∨ ¬ v 17 ∨ v 20 ∨ v 444 ∨ v 33 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  exact u5x5 (d9952 v h) b62 (neg2 b376) b485 b26 b486

theorem d16004 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u9x0 (d15999 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u9x0 (d15992 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b63 : ¬ v 63 := u9x0 (d16002 v h) (neg2 b548) (neg2 b17) b20 b444 (neg2 b425) (neg2 b58) (neg2 b376) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u12x0 (d16003 v h) b62 (neg2 b17) b20 b444 b33 (neg2 b425) b477 (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b27 : v 27 := u11x0 (d13480 v h) b33 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  exact u11x11 (d15963 v h) (neg2 b287) (neg2 b27) b62 (neg2 b374) (neg2 b3) (neg2 b2) (neg2 b17) (neg2 b413) b8 b60 (neg2 b18)

theorem d16005 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : ¬ v 20 := u9x0 (d15992 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b17 : v 17 := u9x0 (d15999 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b548 : ¬ v 548 := u9x0 (d16004 v h) b444 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b86 : ¬ v 86 := u9x1 (d16001 v h) b548 b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b27 : ¬ v 27 := u11x1 (d15963 v h) (neg2 b287) b62 (neg2 b374) (neg2 b3) (neg2 b2) (neg2 b17) (neg2 b413) b8 b60 (neg2 b18)
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  exact u13x13 (d14056 v h) b444 b27 b19 (neg2 b3) b21 b443 b575 b20 b475 b476 b33 (neg2 b6) (neg2 b93)

theorem d16006 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 397 ∨ ¬ v 35 ∨ ¬ v 63 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 444 ∨ v 33 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : v 37 := u10x4 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b19 : ¬ v 19 := u4x0 h.g4.c351 (neg2 b21) (neg2 b35) (neg2 b37)
  have b323 : ¬ v 323 := u5x4 (d9479 v h) (neg2 b275) b17 b19 (neg2 b86)
  exact u2x2 h.g24.c2112 (neg2 b398) b323

theorem d16007 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 20 ∨ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b172 : ¬ v 172 := u11x0 (d16006 v h) b397 (neg2 b35) (neg2 b63) (neg2 b20) b17 (neg2 b444) b33 (neg2 b68) b60 (neg2 b18)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b275 : ¬ v 275 := u10x3 (d15512 v h) (neg2 b173) (neg2 b27) b17 b477 (neg2 b444) b475 (neg2 b508) b33 b476
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b34 : v 34 := u9x0 (d15692 v h) b614 b586 b612 b584 (neg2 b281) b583 b242 b241
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b285 : v 285 := u6x5 (d10014 v h) b89 (neg2 b281) b286 b283 b282
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  exact u3x3 h.g15.c1368 (neg2 b285) (neg2 b94) b26

theorem d16008 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 20 ∨ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : ¬ v 508 := u10x0 (d16007 v h) (neg2 b20) b17 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b36 : v 36 := u9x2 (d13513 v h) b508 b33 (neg2 b378) b7 b476 b475 b507 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b10 : ¬ v 10 := u13x10 (d15557 v h) b8 b586 (neg2 b29) b614 (neg2 b374) (neg2 b61) (neg2 b341) (neg2 b58) b60 b508 b33 b59
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  exact u3x3 h.g32.c2781 (neg2 b550) (neg2 b347) b21

theorem d16009 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 21 ∨ ¬ v 63 ∨ v 508 ∨ ¬ v 75 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  exact u4x4 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d16010 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 241 ∨ ¬ v 75 ∨ v 8 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b36 : v 36 := u11x0 (d16009 v h) (neg2 b21) (neg2 b63) b508 (neg2 b75) b8 (neg2 b341) (neg2 b58) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  exact u9x9 (d15692 v h) b34 b614 b586 b612 b584 (neg2 b281) b583 b242 b241

theorem d16011 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 327 ∨ ¬ v 173 ∨ v 508 ∨ ¬ v 20 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b63 : ¬ v 63 := u12x0 (d16010 v h) b508 (neg2 b20) (neg2 b444) b241 (neg2 b75) b8 b477 (neg2 b58) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b7 : v 7 := u9x4 (d13513 v h) b508 b33 b36 (neg2 b378) b476 b475 b507 b59
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b544 : v 544 := u10x0 (d15565 v h) (neg2 b85) (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b325 : v 325 := u7x3 (d10068 v h) b3 (neg2 b85) b328 b324 b327 (neg2 b323)
  exact u3x3 h.g19.c1678 (neg2 b325) (neg2 b58) b1

theorem d16012 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b508 : ¬ v 508 := u10x0 (d16007 v h) (neg2 b20) b17 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b172 : ¬ v 172 := u10x0 (d16008 v h) (neg2 b20) b17 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b36 : v 36 := u12x0 (d16011 v h) b327 (neg2 b173) b508 (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b35 : v 35 := u8x0 (d15743 v h) b34 b586 b614 (neg2 b281) b583 (neg2 b61) b241
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b10 : ¬ v 10 := u13x10 (d15557 v h) b8 b586 (neg2 b29) b614 (neg2 b374) (neg2 b61) (neg2 b341) (neg2 b58) b60 b508 b33 b59
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d16013 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 578 ∨ v 550 ∨ v 207 ∨ v 20 ∨ v 17 ∨ ¬ v 444 ∨ v 206 ∨ v 414 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b275 : ¬ v 275 := u7x4 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b68) (neg2 b444)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d16014 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 508 ∨ v 578 ∨ v 550 ∨ v 17 ∨ v 138 ∨ ¬ v 444 ∨ v 33 ∨ ¬ v 44 ∨ v 414 ∨ v 477 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d16015 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : ¬ v 20 := u9x0 (d16012 v h) b17 b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b508 : ¬ v 508 := u12x0 (d16013 v h) b578 b550 b207 b20 b17 (neg2 b444) b206 b414 (neg2 b68) b60 b476
  have b137 : v 137 := u14x0 (d16014 v h) b508 b578 b550 b17 b138 (neg2 b444) b33 (neg2 b44) b414 b477 (neg2 b68) b69 b476
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b35 : v 35 := u6x0 (d15402 v h) (neg2 b173) (neg2 b275) b614 (neg2 b61) b33
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d16016 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b36 : ¬ v 36 := u13x2 (d15979 v h) (neg2 b508) (neg2 b17) b257 b138 (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b37 : v 37 := u10x4 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b34 : v 34 := u9x0 (d15692 v h) b614 b586 b612 b584 (neg2 b281) b583 b242 b241
  exact u4x4 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d16017 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b172 : ¬ v 172 := u11x0 (d16016 v h) (neg2 b508) (neg2 b20) (neg2 b17) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u11x0 (d15990 v h) (neg2 b17) (neg2 b173) (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b257 : v 257 := u13x3 (d15979 v h) (neg2 b508) (neg2 b17) (neg2 b36) b138 (neg2 b20) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  exact u7x7 (d10020 v h) (neg2 b88) b34 (neg2 b281) b286 b283 b282 b285

theorem d16018 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b508 : ¬ v 508 := u10x0 (d16017 v h) (neg2 b20) (neg2 b17) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b63 : ¬ v 63 := u12x0 (d16010 v h) b508 (neg2 b20) (neg2 b444) b241 (neg2 b75) b8 b477 (neg2 b58) b60 (neg2 b18) b476
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b323 : ¬ v 323 := u2x1 h.g29.c2584 (neg2 b514)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  exact u11x11 (d13515 v h) (neg2 b34) b508 (neg2 b378) b7 (neg2 b20) b476 b475 b507 (neg2 b17) (neg2 b18) b59

theorem d16019 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ ¬ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b323 : ¬ v 323 := u6x0 (d15352 v h) b584 (neg2 b275) b612 (neg2 b75) b33
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b36 : v 36 := u3x2 h.g39.c3456 (neg2 b614) (neg2 b341)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b30 : ¬ v 30 := u7x1 (d8029 v h) (neg2 b11) b293 (neg2 b2) (neg2 b78) (neg2 b5) b62
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u6x6 (d10043 v h) b30 (neg2 b94) b310 (neg2 b305) b307 b306

theorem d16020 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 17 ∨ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b20 : ¬ v 20 := u9x0 (d16018 v h) (neg2 b17) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b508 : ¬ v 508 := u10x0 (d16019 v h) b20 (neg2 b444) b33 b8 (neg2 b341) (neg2 b68) b60 (neg2 b18) b476
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b10 : ¬ v 10 := u13x10 (d15557 v h) b8 b586 (neg2 b29) b614 (neg2 b374) (neg2 b61) (neg2 b341) (neg2 b58) b60 b508 b33 b59
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b37 : ¬ v 37 := u4x1 h.g6.c523 (neg2 b36) (neg2 b44) (neg2 b45)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  exact u7x7 (d13734 v h) b299 b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)

theorem d16021 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b444 : v 444 := u8x0 (d16005 v h) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b17 : v 17 := u8x0 (d16015 v h) b33 b8 b477 (neg2 b68) b60 b69 b476
  have b20 : ¬ v 20 := u9x0 (d16018 v h) (neg2 b17) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b508 : ¬ v 508 := u10x0 (d16019 v h) b20 (neg2 b444) b33 b8 (neg2 b341) (neg2 b68) b60 (neg2 b18) b476
  have b137 : v 137 := u9x0 (d16020 v h) (neg2 b17) b33 b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b16 : v 16 := u3x2 h.g31.c2726 (neg2 b544) (neg2 b66)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d16022 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 86 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d16023 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 50 ∨ v 89 ∨ v 283 ∨ ¬ v 25 ∨ v 282 ∨ ¬ v 33 ∨ ¬ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u4x1 h.g6.c533 (neg2 b33) (neg2 b49) (neg2 b50)
  have b26 : ¬ v 26 := u4x1 h.g5.c477 (neg2 b25) (neg2 b49) (neg2 b50)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  exact u6x6 (d10014 v h) b89 (neg2 b281) b286 b283 b282 b285

theorem d16024 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b323 : v 323 := u12x0 (d16022 v h) (neg2 b86) b444 (neg2 b20) (neg2 b63) b17 (neg2 b425) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b49 : ¬ v 49 := u10x0 (d16023 v h) (neg2 b102) (neg2 b94) (neg2 b50) b89 b283 (neg2 b25) b282 (neg2 b33) (neg2 b281)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b36 : v 36 := u3x2 h.g21.c1838 (neg2 b346) (neg2 b102)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d16025 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b76 : v 76 := u2x0 h.g14.c1284 (neg2 b63)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b173 : v 173 := u12x0 (d16024 v h) b444 (neg2 b20) (neg2 b508) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b323 : v 323 := u13x0 (d15982 v h) (neg2 b63) (neg2 b27) b17 (neg2 b93) (neg2 b20) b444 (neg2 b425) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b3 : ¬ v 3 := u8x1 (d15981 v h) (neg2 b323) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b328 : v 328 := u13x1 (d15983 v h) (neg2 b323) b138 (neg2 b27) b327 b17 b444 b324 b8 b477 (neg2 b68) b60 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b99 : ¬ v 99 := u3x1 h.g19.c1700 (neg2 b328) b3
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b46 : v 46 := u2x1 h.g9.c843 (neg2 b162)
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  exact u2x2 h.g9.c787 (neg2 b142) b11

theorem d16026 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 397 ∨ v 548 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  exact u3x3 h.g32.c2777 (neg2 b550) (neg2 b323) b17

theorem d16027 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b444 : v 444 := u11x0 (d16025 v h) (neg2 b20) (neg2 b508) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b172 : ¬ v 172 := u10x0 (d16026 v h) b397 b548 (neg2 b444) (neg2 b20) (neg2 b63) b17 (neg2 b68) b60 (neg2 b18)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b25 : ¬ v 25 := u6x1 (d15911 v h) (neg2 b508) (neg2 b173) (neg2 b61) (neg2 b33) b476
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d16028 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 54 ∨ v 580 ∨ ¬ v 85 ∨ ¬ v 21 ∨ v 62 ∨ v 397 ∨ ¬ v 6 ∨ ¬ v 172 ∨ ¬ v 7 ∨ ¬ v 445 ∨ ¬ v 63 ∨ v 485 ∨ v 546 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b53) (neg2 b54)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b27 : v 27 := u9x0 (d15482 v h) (neg2 b172) b580 b582 b29 (neg2 b287) b579 b206 b242
  have b51 : ¬ v 51 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b53)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16029 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b20 : ¬ v 20 := u10x0 (d16027 v h) (neg2 b508) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b444 : ¬ v 444 := u12x6 (d16013 v h) (neg2 b508) b578 b550 b207 b20 b17 b206 b414 (neg2 b68) b60 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b498 : v 498 := u5x4 (d9964 v h) b62 (neg2 b380) b30 b497
  have b580 : ¬ v 580 := u3x0 h.g35.c3104 (neg2 b64) b30
  have b54 : v 54 := u2x1 h.g28.c2503 (neg2 b498)
  have b49 : ¬ v 49 := u4x2 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b54)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b2 : ¬ v 2 := u18x0 (d16028 v h) (neg2 b54) b580 (neg2 b85) (neg2 b21) b62 b397 (neg2 b6) (neg2 b172) (neg2 b7) (neg2 b445) (neg2 b63) b485 b546 (neg2 b341) (neg2 b68) (neg2 b376) (neg2 b18)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b345 : v 345 := u7x5 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b346
  exact u3x3 h.g20.c1830 (neg2 b345) (neg2 b94) b28

theorem d16031 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 445 ∨ ¬ v 63 ∨ v 508 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b21 : ¬ v 21 := u11x1 (d16009 v h) b36 (neg2 b63) b508 (neg2 b75) b8 (neg2 b341) (neg2 b58) b60 (neg2 b18) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d16032 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 172 ∨ v 444 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u12x0 (d16022 v h) (neg2 b86) b444 (neg2 b20) (neg2 b63) b17 (neg2 b425) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b36 : v 36 := u10x0 (d16031 v h) (neg2 b445) (neg2 b63) b508 b8 (neg2 b341) (neg2 b58) b60 (neg2 b18) b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  exact u15x15 (d15744 v h) b34 b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241

theorem d16033 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 548 ∨ v 522 ∨ ¬ v 2 ∨ v 390 ∨ v 375 ∨ v 63 ∨ v 242 ∨ v 241 ∨ ¬ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b62 : ¬ v 62 := u9x0 (d15729 v h) (neg2 b299) b614 b586 b36 b37 b583 b242 b241
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  exact u11x11 (d15707 v h) (neg2 b49) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)

theorem d16034 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 172 ∨ v 444 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u12x0 (d16032 v h) (neg2 b172) b444 (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b36 : v 36 := u18x0 (d16033 v h) (neg2 b548) b522 (neg2 b2) b390 b375 b63 b242 b241 (neg2 b20) b508 b17 (neg2 b33) b8 (neg2 b341) (neg2 b68) b60 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b10 : ¬ v 10 := u12x9 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 b507 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d16035 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 50 ∨ ¬ v 85 ∨ ¬ v 287 ∨ ¬ v 25 ∨ v 508 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b544 : v 544 := u10x0 (d15565 v h) (neg2 b85) (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g6.c540 (neg2 b34) (neg2 b35) (neg2 b50)
  have b62 : ¬ v 62 := u3x1 h.g31.c2723 (neg2 b544) b8
  have b490 : v 490 := u5x2 (d9956 v h) b62 (neg2 b377) b27 b489
  exact u2x2 h.g28.c2481 (neg2 b490) b51

theorem d16036 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 444 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b323 : v 323 := u12x0 (d16034 v h) (neg2 b172) b444 (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b36 : v 36 := u12x0 (d16035 v h) (neg2 b50) (neg2 b85) (neg2 b287) (neg2 b25) b508 (neg2 b33) b8 (neg2 b341) (neg2 b58) b60 b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  exact u15x15 (d15744 v h) b34 b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241

theorem d16037 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 63 ∨ ¬ v 27 ∨ v 522 ∨ v 582 ∨ ¬ v 576 ∨ ¬ v 2 ∨ v 390 ∨ v 375 ∨ ¬ v 173 ∨ ¬ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g5.c462 (neg2 b27) (neg2 b43) (neg2 b44)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b62 : ¬ v 62 := u9x0 (d12622 v h) b582 b614 b579 (neg2 b509) b28 (neg2 b94) b36 (neg2 b102)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  exact u2x2 h.g26.c2333 (neg2 b450) b49

theorem d16038 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u11x0 (d16036 v h) b444 (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b63 : ¬ v 63 := u13x1 (d15982 v h) b323 (neg2 b27) b17 (neg2 b93) (neg2 b20) b444 (neg2 b425) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b36 : v 36 := u19x0 (d16037 v h) b63 (neg2 b27) b522 b582 (neg2 b576) (neg2 b2) b390 b375 (neg2 b173) (neg2 b20) b508 b17 (neg2 b33) b8 (neg2 b341) (neg2 b68) b60 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b10 : ¬ v 10 := u12x9 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 b507 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d16039 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 450 ∨ v 418 ∨ v 241 ∨ ¬ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 33 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inl z))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  exact u15x15 (d15744 v h) b34 b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241

theorem d16040 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b173 : v 173 := u11x0 (d16036 v h) b444 (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b323 : v 323 := u11x0 (d16038 v h) b444 (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b36 : ¬ v 36 := u14x0 (d16039 v h) b450 b418 b241 (neg2 b20) b508 b17 (neg2 b33) (neg2 b425) b477 (neg2 b58) b60 (neg2 b18) b476
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16041 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 172 ∨ v 323 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b444 : v 444 := u10x0 (d16040 v h) (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b63 : ¬ v 63 := u12x0 (d16010 v h) b508 (neg2 b20) (neg2 b444) b241 (neg2 b75) b8 b477 (neg2 b58) b60 (neg2 b18) b476
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b548 : ¬ v 548 := u8x0 (d15750 v h) (neg2 b299) b614 b586 b37 b583 (neg2 b444) b241
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b62 : ¬ v 62 := u9x0 (d15729 v h) (neg2 b299) b614 b586 b36 b37 b583 b242 b241
  have b347 : ¬ v 347 := u6x3 (d4225 v h) b21 (neg2 b86) b548 (neg2 b299) b547
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b529 : v 529 := u5x3 (d9988 v h) b63 (neg2 b380) b38 b530
  have b208 : v 208 := u6x0 (d10536 v h) b29 b27 (neg2 b172) b206 b242
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b46 : v 46 := u2x1 h.g30.c2626 (neg2 b529)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b28 : v 28 := u9x7 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b29
  exact u4x4 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44) (neg2 b46)

theorem d16042 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 3 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 425 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  exact u15x15 (d15744 v h) b34 b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241

theorem d16043 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : v 444 := u10x0 (d16040 v h) (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b36 : ¬ v 36 := u12x0 (d16042 v h) (neg2 b3) (neg2 b61) (neg2 b20) b508 (neg2 b33) (neg2 b425) b477 (neg2 b58) b60 (neg2 b18) b476
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b172 : ¬ v 172 := u12x1 (d16041 v h) b36 b323 (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b62 : ¬ v 62 := u9x0 (d15729 v h) (neg2 b299) b614 b586 b36 b37 b583 b242 b241
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  exact u4x4 (d9756 v h) b62 b25 b481 b482

theorem d16044 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 10 ∨ v 36 ∨ v 578 ∨ v 550 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u13x13 (d15751 v h) (neg2 b275) (neg2 b86) b36 b37 (neg2 b3) b578 b550 (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b444) b547 b241

theorem d16045 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b444 : v 444 := u10x0 (d16040 v h) (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b323 : v 323 := u10x0 (d16043 v h) (neg2 b20) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b36 : ¬ v 36 := u14x0 (d16039 v h) b450 b418 b241 (neg2 b20) b508 b17 (neg2 b33) (neg2 b425) b477 (neg2 b58) b60 (neg2 b18) b476
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b172 : ¬ v 172 := u12x0 (d16044 v h) (neg2 b10) b36 b578 b550 (neg2 b444) (neg2 b20) (neg2 b33) (neg2 b341) (neg2 b68) b60 (neg2 b18)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b37 : v 37 := u7x1 (d15372 v h) b35 (neg2 b299) b614 b586 (neg2 b61) b583
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b16 : v 16 := u3x2 h.g24.c2189 (neg2 b413) (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d16046 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 62 ∨ ¬ v 85 ∨ ¬ v 25 ∨ ¬ v 287 ∨ v 508 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b50 : ¬ v 50 := u12x1 (d16035 v h) b36 (neg2 b85) (neg2 b287) (neg2 b25) b508 (neg2 b33) b8 (neg2 b341) (neg2 b58) b60 b476
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  exact u5x5 (d9952 v h) b62 (neg2 b376) b485 b26 b486

theorem d16047 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 444 ∨ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b36 : v 36 := u12x0 (d16046 v h) b62 (neg2 b85) (neg2 b25) (neg2 b287) b508 (neg2 b33) b8 (neg2 b341) (neg2 b58) b60 b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b27 : ¬ v 27 := u8x2 (d15981 v h) (neg2 b323) (neg2 b3) b17 b444 (neg2 b413) b477 b476
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  have b101 : ¬ v 101 := u6x4 (d10268 v h) b27 (neg2 b287) b610 b608 b607
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d16048 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b173 : v 173 := u11x0 (d16047 v h) b444 b20 b508 b17 (neg2 b33) b8 b477 (neg2 b68) b60 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b612 : v 612 := u9x0 (d15996 v h) (neg2 b36) (neg2 b102) b614 (neg2 b7) (neg2 b287) (neg2 b281) (neg2 b68) (neg2 b376)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d16049 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 19 ∨ ¬ v 2 ∨ v 402 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b46 : ¬ v 46 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d16050 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 444 ∨ v 578 ∨ v 550 ∨ v 17 ∨ v 385 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b22 : ¬ v 22 := u7x0 (d16049 v h) (neg2 b43) (neg2 b19) (neg2 b2) b402 (neg2 b68) (neg2 b18)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : v 576 := u7x4 (d15522 v h) b17 b550 b578 (neg2 b275) b548 (neg2 b68)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b43)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d16051 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 19 ∨ ¬ v 3 ∨ ¬ v 61 ∨ v 508 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b37 : v 37 := u7x1 (d15372 v h) b35 (neg2 b299) b614 b586 (neg2 b61) b583
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d16052 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 444 ∨ v 578 ∨ v 550 ∨ v 508 ∨ v 17 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b323 : v 323 := u10x0 (d16050 v h) (neg2 b444) b578 b550 b17 b385 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b276 : ¬ v 276 := u3x0 h.g15.c1300 (neg2 b73) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b616 : ¬ v 616 := u5x0 (d15382 v h) (neg2 b22) (neg2 b19) (neg2 b64) (neg2 b61)
  have b588 : ¬ v 588 := u5x0 (d11338 v h) (neg2 b19) (neg2 b22) (neg2 b61) (neg2 b64)
  have b36 : v 36 := u12x0 (d16051 v h) (neg2 b19) (neg2 b3) (neg2 b61) b508 (neg2 b33) b8 (neg2 b341) (neg2 b58) b60 (neg2 b18) b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b103 : ¬ v 103 := u4x2 (d10468 v h) b41 (neg2 b323) b616
  have b96 : ¬ v 96 := u4x2 (d10466 v h) b41 (neg2 b323) b588
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  exact u7x7 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279 (neg2 b275)

theorem d16053 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u7x0 (d16021 v h) b8 b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b508 : ¬ v 508 := u9x0 (d16029 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b20 : ¬ v 20 := u9x0 (d16045 v h) b17 (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b444 : v 444 := u10x0 (d16048 v h) b20 b508 b17 (neg2 b33) b8 b477 (neg2 b68) b60 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b323 : v 323 := u10x0 (d16050 v h) (neg2 b444) b578 b550 b17 b385 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b172 : ¬ v 172 := u13x0 (d16052 v h) (neg2 b444) b578 b550 b508 b17 (neg2 b33) b8 (neg2 b341) (neg2 b68) b60 b69 b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b34 : v 34 := u15x0 (d15744 v h) b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b608 : v 608 := u6x3 (d10269 v h) (neg2 b281) b26 b610 (neg2 b101) b607
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b27 : v 27 := u3x2 h.g38.c3398 (neg2 b608) (neg2 b61)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d16054 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 614 ∨ v 586 ∨ ¬ v 63 ∨ v 34 ∨ ¬ v 281 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  exact u9x9 (d15692 v h) b34 b614 b586 b612 b584 (neg2 b281) b583 b242 b241

theorem d16055 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ ¬ v 37 ∨ v 62 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 34 ∨ ¬ v 17 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b207 : ¬ v 207 := u18x0 (d15965 v h) (neg2 b37) (neg2 b275) b62 (neg2 b74) (neg2 b374) (neg2 b3) (neg2 b508) (neg2 b2) (neg2 b17) (neg2 b20) b444 b8 b477 (neg2 b58) b60 (neg2 b18) b476
  have b329 : v 329 := u9x0 (d15987 v h) (neg2 b3) (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : ¬ v 102 := u13x1 (d15978 v h) (neg2 b329) (neg2 b94) (neg2 b508) (neg2 b17) b34 (neg2 b20) (neg2 b281) b477 (neg2 b68) (neg2 b376) (neg2 b18) b476
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d16056 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 20 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 44 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b329 : v 329 := u9x0 (d15987 v h) (neg2 b3) (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60
  exact u5x5 (d10361 v h) b26 (neg2 b329) b477 b476 b475

theorem d16057 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b37 : v 37 := u7x0 (d16054 v h) b614 b586 (neg2 b63) b34 (neg2 b281) b583
  have b21 : ¬ v 21 := u4x1 h.g4.c340 (neg2 b17) (neg2 b33) (neg2 b37)
  have b323 : ¬ v 323 := u10x0 (d16056 v h) (neg2 b20) (neg2 b508) (neg2 b17) (neg2 b44) b477 (neg2 b58) b60 (neg2 b18) b476
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  exact u14x14 (d16055 v h) b323 b444 (neg2 b37) b62 (neg2 b20) (neg2 b508) b34 (neg2 b17) b8 b477 (neg2 b68) b60 (neg2 b18) b476

theorem d16058 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 63 ∨ ¬ v 17 ∨ ¬ v 413 ∨ ¬ v 425 ∨ ¬ v 341 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b548 : ¬ v 548 := u9x1 (d16002 v h) (neg2 b63) (neg2 b17) b20 b444 (neg2 b425) (neg2 b58) (neg2 b376) (neg2 b18)
  exact u9x9 (d16001 v h) b548 (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476

theorem d16059 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 33 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b20 : ¬ v 20 := u10x0 (d16057 v h) (neg2 b508) (neg2 b17) (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b444 : v 444 := u12x0 (d16058 v h) (neg2 b86) b20 (neg2 b63) (neg2 b17) (neg2 b413) (neg2 b425) (neg2 b341) (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b36 : v 36 := u3x2 h.g39.c3456 (neg2 b614) (neg2 b341)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d16060 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 35 ∨ v 521 ∨ v 34 ∨ v 517 ∨ ¬ v 377 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d16061 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 35 ∨ v 521 ∨ v 389 ∨ v 277 ∨ v 586 ∨ v 614 ∨ ¬ v 347 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 68 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b63 : v 63 := u9x0 (d16060 v h) (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b37 : v 37 := u7x0 (d16054 v h) b614 b586 (neg2 b63) b34 (neg2 b281) b583
  have b45 : ¬ v 45 := u4x3 h.g6.c523 (neg2 b36) (neg2 b37) (neg2 b44)
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  exact u11x11 (d15697 v h) (neg2 b347) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276

theorem d16062 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 45 ∨ ¬ v 347 ∨ ¬ v 44 ∨ ¬ v 341 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d16063 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b33 : v 33 := u7x0 (d16021 v h) b8 b477 (neg2 b68) b60 b69 b476
  have b17 : v 17 := u7x0 (d16053 v h) b8 b477 (neg2 b68) b60 b69 b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b508 : ¬ v 508 := u9x0 (d16059 v h) (neg2 b17) (neg2 b33) b8 b477 (neg2 b68) b60 (neg2 b18) b476
  have b36 : v 36 := u9x0 (d13517 v h) b34 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b61 : ¬ v 61 := u15x11 (d15744 v h) b34 b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) b60 (neg2 b33) b241
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b323 : v 323 := u14x0 (d16061 v h) b35 b521 b389 b277 b586 b614 (neg2 b347) (neg2 b36) b34 (neg2 b281) (neg2 b44) (neg2 b68) (neg2 b376)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b63 : ¬ v 63 := u7x3 (d16054 v h) b37 b614 b586 b34 (neg2 b281) b583
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b375 : ¬ v 375 := u5x0 (d16062 v h) (neg2 b45) (neg2 b347) (neg2 b44) (neg2 b341)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d16065 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 323 ∨ v 36 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b86 : ¬ v 86 := u12x3 (d15956 v h) (neg2 b2) b17 b36 (neg2 b20) b444 b33 (neg2 b44) b477 (neg2 b68) (neg2 b18) b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d16066 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 36 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b2 : ¬ v 2 := u12x0 (d16065 v h) b323 b36 b444 (neg2 b20) (neg2 b63) b33 b17 b477 (neg2 b68) (neg2 b18) b476
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16067 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 546 ∨ v 19 ∨ ¬ v 281 ∨ v 2 ∨ ¬ v 287 ∨ v 550 ∨ v 4 ∨ ¬ v 20 ∨ ¬ v 63 ∨ ¬ v 8 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d16069 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 41 ∨ v 434 ∨ ¬ v 323 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g5.c453 (neg2 b25) (neg2 b30) (neg2 b41)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d16070 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b546 : ¬ v 546 := u8x0 (d16069 v h) (neg2 b41) b434 (neg2 b323) b477 (neg2 b58) b60 b476
  have b173 : v 173 := u12x0 (d16067 v h) b546 b19 (neg2 b281) b2 (neg2 b287) b550 b4 (neg2 b20) (neg2 b63) (neg2 b8) (neg2 b68)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u7x1 (d12003 v h) (neg2 b323) b444 b17 b575 b19 (neg2 b93)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d16071 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 275 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b86 : ¬ v 86 := u12x4 (d15973 v h) (neg2 b2) (neg2 b63) b17 (neg2 b36) (neg2 b20) b444 b33 b477 (neg2 b68) (neg2 b18) b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u10x10 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)

theorem d16072 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : ¬ v 323 := u11x0 (d16070 v h) b444 (neg2 b20) (neg2 b63) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b36 : v 36 := u13x1 (d16066 v h) b323 b444 (neg2 b20) (neg2 b63) b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b2 : ¬ v 2 := u12x0 (d16071 v h) (neg2 b275) (neg2 b36) b444 (neg2 b20) (neg2 b63) b33 b17 b477 (neg2 b68) (neg2 b18) b476
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16073 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 275 ∨ v 584 ∨ v 612 ∨ v 242 ∨ v 241 ∨ v 33 ∨ ¬ v 341 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d16074 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 37 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 33 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u10x10 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)

theorem d16075 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 138 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u8x0 (d16073 v h) (neg2 b275) b584 b612 b242 b241 b33 (neg2 b341)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b2 : ¬ v 2 := u8x0 (d16074 v h) b37 (neg2 b21) (neg2 b20) (neg2 b63) b33 (neg2 b68) (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b27 : ¬ v 27 := u10x1 (d15512 v h) (neg2 b173) b17 (neg2 b275) b477 (neg2 b444) b475 (neg2 b508) b33 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16076 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b444 : v 444 := u11x0 (d16072 v h) (neg2 b20) (neg2 b63) b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b275 : ¬ v 275 := u12x0 (d16075 v h) b138 (neg2 b444) (neg2 b20) (neg2 b508) b33 b17 (neg2 b8) b477 (neg2 b68) (neg2 b18) b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d16077 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 44 ∨ ¬ v 281 ∨ ¬ v 2 ∨ v 346 ∨ v 62 ∨ v 444 ∨ v 328 ∨ ¬ v 208 ∨ v 20 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b136 : ¬ v 136 := u4x1 h.g40.c3556 (neg2 b68) (neg2 b375) (neg2 b413)
  have b3 : ¬ v 3 := u17x0 (d15993 v h) b346 b62 b328 b288 (neg2 b208) (neg2 b172) b17 b20 b444 b324 b489 (neg2 b413) (neg2 b44) b477 (neg2 b68) b476
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b51 : v 51 := u8x0 (d15795 v h) b421 b5 (neg2 b44) (neg2 b8) (neg2 b377) b60 b59
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b51) (neg2 b53)

theorem d16078 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 281 ∨ ¬ v 2 ∨ v 346 ∨ v 62 ∨ v 444 ∨ v 328 ∨ ¬ v 208 ∨ v 20 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b413 : ¬ v 413 := u18x0 (d16077 v h) (neg2 b44) (neg2 b281) (neg2 b2) b346 b62 b444 b328 (neg2 b208) b20 (neg2 b63) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  exact u6x6 (d10212 v h) b27 (neg2 b287) b582 b579 (neg2 b94) b580

theorem d16079 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 2 ∨ v 36 ∨ v 614 ∨ v 586 ∨ v 444 ∨ v 328 ∨ v 20 ∨ ¬ v 508 ∨ v 81 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b44 : ¬ v 44 := u17x0 (d16078 v h) (neg2 b281) (neg2 b2) b346 b62 b444 b328 (neg2 b208) b20 (neg2 b63) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b61 : v 61 := u5x0 (d9932 v h) (neg2 b378) b20 b457 b458
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b37 : v 37 := u7x0 (d16054 v h) b614 b586 (neg2 b63) b34 (neg2 b281) b583
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c351 (neg2 b19) (neg2 b35) (neg2 b37)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g4.c354 (neg2 b19) (neg2 b24) (neg2 b35) (neg2 b40)

theorem d16080 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 346 ∨ ¬ v 25 ∨ ¬ v 323 ∨ ¬ v 7 ∨ v 328 ∨ ¬ v 208 ∨ v 20 ∨ v 342 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  exact u4x4 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d16081 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 614 ∨ v 586 ∨ v 444 ∨ v 328 ∨ v 20 ∨ ¬ v 508 ∨ v 81 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b3 : ¬ v 3 := u13x0 (d16080 v h) b346 (neg2 b25) (neg2 b323) (neg2 b7) b328 (neg2 b208) b20 b342 b17 (neg2 b8) (neg2 b341) (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b2 : ¬ v 2 := u17x1 (d16079 v h) (neg2 b281) b36 b614 b586 b444 b328 b20 (neg2 b508) b81 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b4 : ¬ v 4 := u4x0 h.g3.c288 (neg2 b6) (neg2 b50) (neg2 b51)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d16082 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 36 ∨ v 409 ∨ v 397 ∨ ¬ v 7 ∨ ¬ v 508 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b9 : ¬ v 9 := u4x1 h.g1.c103 (neg2 b7) (neg2 b36) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b56 : v 56 := u2x1 h.g24.c2147 (neg2 b410)
  exact u4x4 (d9472 v h) (neg2 b56) (neg2 b508) (neg2 b53) (neg2 b612)

theorem d16083 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b20 : ¬ v 20 := u10x0 (d16076 v h) (neg2 b508) b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b36 : v 36 := u15x0 (d16081 v h) b614 b586 b444 b328 b20 (neg2 b508) b81 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b612 : ¬ v 612 := u7x0 (d16082 v h) (neg2 b36) b409 b397 (neg2 b7) (neg2 b508) (neg2 b68)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u9x6 (d15996 v h) b612 (neg2 b36) (neg2 b102) b614 (neg2 b7) (neg2 b287) (neg2 b68) (neg2 b376)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d16084 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b20 : ¬ v 20 := u10x0 (d16076 v h) (neg2 b508) b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b444 : v 444 := u10x0 (d16083 v h) (neg2 b508) b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b275 : ¬ v 275 := u7x4 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b68) (neg2 b444)
  have b414 : v 414 := u12x8 (d16013 v h) (neg2 b508) b578 b550 b207 b20 b17 (neg2 b444) b206 (neg2 b68) b60 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u10x0 (d16050 v h) (neg2 b444) b578 b550 b17 b385 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b32 : v 32 := u6x0 (d10210 v h) (neg2 b317) b582 b579 (neg2 b94) b580
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d16085 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 444 ∨ ¬ v 20 ∨ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b7 : v 7 := u9x4 (d13513 v h) b508 b33 b36 (neg2 b378) b476 b475 b507 b59
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b10 : v 10 := u7x4 (d15182 v h) b2 b508 (neg2 b379) b60 b33 b373
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d16086 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 444 ∨ ¬ v 20 ∨ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u12x0 (d16085 v h) b444 (neg2 b20) b508 b33 b17 (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b44 : ¬ v 44 := u12x7 (d15972 v h) b508 b17 b509 b34 (neg2 b20) b444 b33 b477 (neg2 b58) b60 b476
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16087 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 20 ∨ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b275 : ¬ v 275 := u12x0 (d16086 v h) b444 (neg2 b20) b508 b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b10 : v 10 := u7x4 (d15182 v h) b2 b508 (neg2 b379) b60 b33 b373
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d16088 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 20 ∨ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b508 : ¬ v 508 := u8x0 (d16084 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b444 : v 444 := u11x0 (d16087 v h) (neg2 b20) b508 b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b10 : ¬ v 10 := u11x8 (d15558 v h) (neg2 b20) b17 (neg2 b8) (neg2 b35) (neg2 b36) (neg2 b347) (neg2 b374) (neg2 b444) b70 b69
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : ¬ v 44 := u4x3 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43)
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d16089 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : ¬ v 508 := u8x0 (d16084 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b444 : v 444 := u11x0 (d16087 v h) (neg2 b20) b508 b33 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b374 : ¬ v 374 := u9x0 (d16088 v h) (neg2 b20) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : v 10 := u7x4 (d15182 v h) b2 b508 (neg2 b379) b60 b33 b373
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b576 : v 576 := u6x2 (d10206 v h) b21 (neg2 b299) b578 b575 (neg2 b93)
  have b546 : ¬ v 546 := u8x0 (d16069 v h) (neg2 b41) b434 (neg2 b323) b477 (neg2 b58) b60 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  exact u5x5 (d15917 v h) (neg2 b544) (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b61)

theorem d16090 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 323 ∨ v 397 ∨ ¬ v 7 ∨ ¬ v 287 ∨ v 508 ∨ v 33 ∨ ¬ v 8 ∨ ¬ v 68 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b10 : v 10 := u6x4 (d15406 v h) (neg2 b323) b3 b508 b60 b33
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b51 : ¬ v 51 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b53)
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d16091 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 20 ∨ v 508 ∨ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b342 : ¬ v 342 := u3x0 h.g20.c1807 (neg2 b73) b20
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b3 : v 3 := u10x0 (d16090 v h) (neg2 b323) b397 (neg2 b7) (neg2 b287) b508 b33 (neg2 b8) (neg2 b68) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b346 : v 346 := u13x1 (d16080 v h) (neg2 b3) (neg2 b25) (neg2 b323) (neg2 b7) b328 (neg2 b208) b20 b342 b17 (neg2 b8) (neg2 b341) (neg2 b68)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b36 : v 36 := u3x2 h.g21.c1838 (neg2 b346) (neg2 b102)
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d16092 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b508 : ¬ v 508 := u8x0 (d16084 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b20 : ¬ v 20 := u8x0 (d16089 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b444 : v 444 := u10x0 (d16091 v h) b20 b508 b33 b17 (neg2 b8) b477 (neg2 b68) b60 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b385 : v 385 := u10x5 (d16050 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b281 : ¬ v 281 := u2x1 h.g23.c2077 (neg2 b385)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d16093 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b324 : ¬ v 324 := u3x0 h.g19.c1672 (neg2 b73) b17
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b508 : ¬ v 508 := u8x0 (d16084 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b20 : ¬ v 20 := u8x0 (d16089 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b342 : ¬ v 342 := u3x0 h.g20.c1807 (neg2 b73) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b444 : v 444 := u10x0 (d16091 v h) b20 b508 b33 b17 (neg2 b8) b477 (neg2 b68) b60 b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b323 : v 323 := u8x0 (d16092 v h) b33 b17 b477 (neg2 b68) b60 b69 b476
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b346 : v 346 := u13x1 (d16080 v h) (neg2 b3) (neg2 b25) (neg2 b323) (neg2 b7) b328 (neg2 b208) b20 b342 b17 (neg2 b8) (neg2 b341) (neg2 b68)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b36 : v 36 := u3x2 h.g21.c1838 (neg2 b346) (neg2 b102)
  have b63 : v 63 := u15x0 (d15365 v h) (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b33 b476
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b52 : ¬ v 52 := u4x2 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b53)
  exact u3x3 h.g12.c1049 (neg2 b208) (neg2 b97) b52

theorem d16094 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 44 ∨ v 398 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d16095 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 275 ∨ v 444 ∨ ¬ v 63 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u9x3 (d15606 v h) b17 (neg2 b275) b477 b443 b475 b576 b444 b476
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d16096 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 21 ∨ v 398 ∨ v 386 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b2 : ¬ v 2 := u7x1 (d16094 v h) (neg2 b21) (neg2 b44) b398 (neg2 b20) (neg2 b68) (neg2 b18)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d16097 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 444 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : ¬ v 323 := u11x0 (d16070 v h) b444 (neg2 b20) (neg2 b63) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : v 21 := u8x0 (d16095 v h) (neg2 b275) b444 (neg2 b63) b17 b477 (neg2 b68) b476
  have b44 : ¬ v 44 := u8x0 (d16096 v h) (neg2 b21) b398 b386 (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d16098 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 53 ∨ v 62 ∨ ¬ v 2 ∨ v 405 ∨ v 485 ∨ ¬ v 94 ∨ ¬ v 7 ∨ ¬ v 445 ∨ ¬ v 63 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  exact u4x4 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b53) (neg2 b55)

theorem d16099 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b20 : ¬ v 20 := u10x0 (d16097 v h) b444 (neg2 b63) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b328 : v 328 := u15x4 (d16081 v h) b36 b614 b586 b444 b20 (neg2 b508) b81 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b21 : ¬ v 21 := u15x0 (d16098 v h) (neg2 b53) b62 (neg2 b2) b405 b485 (neg2 b94) (neg2 b7) (neg2 b445) (neg2 b63) (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u9x8 (d6282 v h) b548 b444 b475 (neg2 b86) b547 b443 b20 b476
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  exact u2x2 h.g10.c925 (neg2 b177) b11

theorem d16100 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 323 ∨ ¬ v 287 ∨ v 20 ∨ ¬ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 458 ∨ ¬ v 378 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  exact u5x5 (d9932 v h) b61 (neg2 b378) b20 b457 b458

theorem d16101 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 508 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : ¬ v 20 := u10x0 (d16097 v h) b444 (neg2 b63) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b36 : ¬ v 36 := u10x0 (d16100 v h) (neg2 b323) (neg2 b287) b20 (neg2 b508) (neg2 b33) (neg2 b8) b458 (neg2 b378) b60
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b2 : ¬ v 2 := u11x1 (d16099 v h) b36 b444 (neg2 b508) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b328 : v 328 := u15x4 (d16081 v h) b36 b614 b586 b444 b20 (neg2 b508) b81 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b50) (neg2 b53)
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  exact u3x3 h.g32.c2765 (neg2 b548) (neg2 b63) b21

theorem d16102 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 394 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b44 : ¬ v 44 := u8x0 (d16096 v h) (neg2 b21) b398 b386 (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d16103 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 444 ∨ ¬ v 508 ∨ ¬ v 33 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u7x0 (d16102 v h) (neg2 b20) (neg2 b21) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b173 : ¬ v 173 := u6x2 (d15911 v h) (neg2 b508) (neg2 b25) (neg2 b61) (neg2 b33) b476
  have b275 : ¬ v 275 := u7x4 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b68) (neg2 b444)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  exact u10x10 (d16026 v h) (neg2 b172) b397 b548 (neg2 b444) (neg2 b20) (neg2 b63) b17 (neg2 b68) b60 (neg2 b18)

theorem d16104 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u7x0 (d16093 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b444 : v 444 := u10x0 (d16101 v h) (neg2 b508) (neg2 b33) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b20 : ¬ v 20 := u10x0 (d16103 v h) (neg2 b444) (neg2 b508) (neg2 b33) b17 b477 (neg2 b68) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b275 : ¬ v 275 := u7x4 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b68) (neg2 b444)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b414 : v 414 := u12x8 (d16013 v h) (neg2 b508) b578 b550 b207 b20 b17 (neg2 b444) b206 (neg2 b68) b60 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u10x0 (d16050 v h) (neg2 b444) b578 b550 b17 b385 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  exact u4x4 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d16105 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 10 ∨ ¬ v 3 ∨ v 449 ∨ v 21 ∨ v 63 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 526 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : ¬ v 49 := u10x1 (d15673 v h) (neg2 b3) b526 b21 (neg2 b8) (neg2 b10) (neg2 b378) b63 b61 (neg2 b33)
  exact u2x2 h.g26.c2333 (neg2 b450) b49

theorem d16106 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 299 ∨ v 518 ∨ v 550 ∨ ¬ v 335 ∨ ¬ v 275 ∨ v 21 ∨ v 390 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 526 ∨ v 394 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b43) (neg2 b44)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b61 : v 61 := u11x0 (d16105 v h) (neg2 b10) (neg2 b3) b449 b21 b63 (neg2 b33) b17 (neg2 b8) b526 (neg2 b378)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d16107 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u10x2 (d16097 v h) (neg2 b20) b444 b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b2 : ¬ v 2 := u18x0 (d16106 v h) (neg2 b299) b518 b550 (neg2 b335) (neg2 b275) b21 b390 b63 (neg2 b20) (neg2 b33) b17 (neg2 b8) b526 b394 (neg2 b68) b60 (neg2 b18)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16108 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 50 ∨ ¬ v 7 ∨ v 397 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d16109 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u12x0 (d16107 v h) b444 (neg2 b20) b508 (neg2 b33) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b21 : ¬ v 21 := u7x0 (d16108 v h) (neg2 b50) (neg2 b7) b397 (neg2 b20) (neg2 b68) (neg2 b18)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : ¬ v 29 := u4x1 h.g5.c452 (neg2 b25) (neg2 b41) (neg2 b45)
  exact u5x5 (d10362 v h) (neg2 b347) b29 b477 b476 b475

theorem d16110 (v : Nat → Prop) (h : Inputs v) : v 550 ∨ ¬ v 2 ∨ v 323 ∨ ¬ v 444 ∨ ¬ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : ¬ v 550 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b578 : v 578 := u10x2 (d16050 v h) b323 (neg2 b444) b550 b17 b385 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b40 : ¬ v 40 := u8x0 (d10960 v h) (neg2 b2) b410 (neg2 b43) b59 (neg2 b382) (neg2 b34) (neg2 b35)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b48 : v 48 := u2x1 h.g30.c2648 (neg2 b537)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b24 : ¬ v 24 := u4x1 h.g4.c386 (neg2 b20) (neg2 b44) (neg2 b48)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d16111 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 323 ∨ ¬ v 444 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b550 : v 550 := u12x0 (d16110 v h) (neg2 b2) b323 (neg2 b444) (neg2 b20) b508 b17 (neg2 b341) (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b347 : ¬ v 347 := u3x1 h.g32.c2781 (neg2 b550) b21
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b40 : ¬ v 40 := u8x0 (d10960 v h) (neg2 b2) b410 (neg2 b43) b59 (neg2 b382) (neg2 b34) (neg2 b35)
  have b41 : ¬ v 41 := u4x2 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b43)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b48 : v 48 := u2x1 h.g30.c2648 (neg2 b537)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b24 : ¬ v 24 := u4x1 h.g4.c386 (neg2 b20) (neg2 b44) (neg2 b48)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x2 (d10756 v h) b36 (neg2 b95)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : ¬ v 86 := u7x1 (d10040 v h) b21 (neg2 b299) b301 b300 b303 b304
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d16112 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 444 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : ¬ v 2 := u12x0 (d16111 v h) b323 (neg2 b444) (neg2 b20) b508 (neg2 b33) b17 (neg2 b341) (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b158 : v 158 := u7x1 (d14000 v h) (neg2 b544) (neg2 b444) (neg2 b20) b34 (neg2 b36) b159
  have b333 : v 333 := u7x5 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b330
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  exact u3x3 h.g19.c1738 (neg2 b333) (neg2 b92) b4

theorem d16113 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b398 : v 398 := u7x3 (d16094 v h) (neg2 b21) (neg2 b2) (neg2 b44) (neg2 b20) (neg2 b68) (neg2 b18)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u2x2 h.g24.c2113 (neg2 b398) (neg2 b347)

theorem d16114 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 606 ∨ v 578 ∨ v 550 ∨ ¬ v 444 ∨ ¬ v 20 ∨ v 508 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b2 : ¬ v 2 := u7x0 (d16113 v h) (neg2 b21) (neg2 b20) b508 (neg2 b341) (neg2 b68) (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b374 : ¬ v 374 := u12x1 (d15912 v h) b17 b550 b578 b606 (neg2 b93) b182 (neg2 b20) (neg2 b444) (neg2 b8) b70 b69
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d16115 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 323 ∨ ¬ v 444 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b276 : ¬ v 276 := u3x0 h.g15.c1300 (neg2 b73) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b277 : v 277 := u8x5 (d15787 v h) (neg2 b323) b560 b616 b588 (neg2 b275) b41 b276
  exact u2x2 h.g15.c1304 (neg2 b277) b82

theorem d16116 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 184 ∨ v 182 ∨ ¬ v 444 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b14 : ¬ v 14 := u4x1 h.g2.c189 (neg2 b8) (neg2 b20) (neg2 b23)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d16117 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u7x0 (d16104 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b33 : v 33 := u7x0 (d16093 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b444 : v 444 := u11x0 (d16109 v h) (neg2 b20) b508 (neg2 b33) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b323 : v 323 := u12x0 (d16112 v h) (neg2 b444) (neg2 b20) b508 (neg2 b33) b17 (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18) b69
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b21 : ¬ v 21 := u14x0 (d16114 v h) b606 b578 b550 (neg2 b444) (neg2 b20) b508 b17 (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18) b69
  have b7 : v 7 := u10x0 (d16115 v h) (neg2 b323) (neg2 b444) (neg2 b20) b17 (neg2 b8) (neg2 b341) (neg2 b68) b60 b69
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b374 : ¬ v 374 := u12x1 (d15912 v h) b17 b550 b578 b606 (neg2 b93) b182 (neg2 b20) (neg2 b444) (neg2 b8) b70 b69
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b576 : ¬ v 576 := u7x0 (d16116 v h) b184 b182 (neg2 b444) (neg2 b20) b79 (neg2 b8)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b544 : ¬ v 544 := u7x0 (d14000 v h) b158 (neg2 b444) (neg2 b20) b34 (neg2 b36) b159
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d16118 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 27 ∨ ¬ v 53 ∨ ¬ v 509 ∨ ¬ v 2 ∨ ¬ v 21 ∨ v 405 ∨ ¬ v 7 ∨ ¬ v 445 ∨ v 20 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b62 : v 62 := u15x2 (d16098 v h) (neg2 b21) (neg2 b53) (neg2 b2) b405 b485 (neg2 b94) (neg2 b7) (neg2 b445) (neg2 b63) (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  exact u4x4 (d10672 v h) (neg2 b509) (neg2 b19) (neg2 b445) (neg2 b305)

theorem d16119 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 86 ∨ v 486 ∨ ¬ v 35 ∨ ¬ v 25 ∨ v 485 ∨ v 20 ∨ ¬ v 33 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b62 : v 62 := u5x0 (d9952 v h) (neg2 b376) b485 b26 b486
  exact u7x7 (d6884 v h) (neg2 b378) (neg2 b86) b475 (neg2 b62) b476 b19 b20

theorem d16120 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 63 ∨ ¬ v 509 ∨ v 518 ∨ ¬ v 2 ∨ ¬ v 323 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 526 ∨ ¬ v 378 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  exact u5x5 (d9984 v h) b63 (neg2 b378) b36 b526 b525

theorem d16121 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 21 ∨ ¬ v 375 ∨ v 405 ∨ v 397 ∨ ¬ v 7 ∨ ¬ v 445 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b63 : ¬ v 63 := u16x0 (d16118 v h) b27 (neg2 b53) (neg2 b509) (neg2 b2) (neg2 b21) b405 (neg2 b7) (neg2 b445) b20 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : v 34 := u12x0 (d16120 v h) b63 (neg2 b509) b518 (neg2 b2) (neg2 b323) (neg2 b7) (neg2 b33) (neg2 b8) b526 (neg2 b378) b60
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b86 : ¬ v 86 := u12x1 (d16119 v h) (neg2 b34) b486 (neg2 b35) (neg2 b25) b485 b20 (neg2 b33) (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b62 : v 62 := u5x0 (d9952 v h) (neg2 b376) b485 b26 b486
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u4x4 (d8494 v h) (neg2 b62) b36 b27 b172

theorem d16122 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 375 ∨ v 405 ∨ v 397 ∨ v 385 ∨ ¬ v 7 ∨ ¬ v 445 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : ¬ v 2 := u16x0 (d16121 v h) (neg2 b21) (neg2 b375) b405 b397 (neg2 b7) (neg2 b445) b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b50) (neg2 b51)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b44 : ¬ v 44 := u4x2 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b45)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  exact u2x2 h.g27.c2352 (neg2 b457) b44

theorem d16123 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b21 : ¬ v 21 := u16x0 (d16122 v h) (neg2 b375) b405 b397 b385 (neg2 b7) (neg2 b445) b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : ¬ v 45 := u4x3 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b41)
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d16124 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u7x0 (d16117 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b33 : v 33 := u7x0 (d16093 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b508 : ¬ v 508 := u7x0 (d16104 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b444 : v 444 := u11x0 (d16123 v h) b20 b508 (neg2 b33) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b385 : v 385 := u10x5 (d16050 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b281 : ¬ v 281 := u2x1 h.g23.c2077 (neg2 b385)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b43 : ¬ v 43 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d16125 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 25 ∨ v 418 ∨ ¬ v 444 ∨ v 342 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b10 : ¬ v 10 := u12x3 (d15752 v h) (neg2 b3) (neg2 b8) b20 (neg2 b68) (neg2 b444) b477 b547 (neg2 b33) b241 b59 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  exact u3x3 h.g8.c759 (neg2 b136) (neg2 b83) b50

theorem d16126 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 375 ∨ ¬ v 25 ∨ ¬ v 444 ∨ v 342 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  exact u7x7 (d10087 v h) b20 (neg2 b86) b342 b343 (neg2 b341) b345 b346

theorem d16127 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 63 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 323 ∨ ¬ v 444 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b10 : ¬ v 10 := u12x3 (d15752 v h) (neg2 b3) (neg2 b8) b20 (neg2 b68) (neg2 b444) b477 b547 (neg2 b33) b241 b59 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b34 : v 34 := u12x0 (d16120 v h) b63 (neg2 b509) b518 (neg2 b2) (neg2 b323) (neg2 b7) (neg2 b33) (neg2 b8) b526 (neg2 b378) b60
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d16128 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 323 ∨ ¬ v 444 ∨ v 342 ∨ v 20 ∨ v 508 ∨ ¬ v 33 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b375 : v 375 := u13x0 (d16125 v h) (neg2 b25) b418 (neg2 b444) b342 b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 b476
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b21 : ¬ v 21 := u15x0 (d16126 v h) (neg2 b2) (neg2 b375) (neg2 b25) (neg2 b444) b342 b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b3 : ¬ v 3 := u14x0 (d16127 v h) b63 (neg2 b2) (neg2 b7) (neg2 b323) (neg2 b444) b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  exact u8x8 (d15743 v h) b35 b34 b586 b614 (neg2 b281) b583 (neg2 b61) b241

theorem d16129 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b33 : v 33 := u7x0 (d16093 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b508 : ¬ v 508 := u7x0 (d16104 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b20 : ¬ v 20 := u7x0 (d16117 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b342 : ¬ v 342 := u3x0 h.g20.c1807 (neg2 b73) b20
  have b444 : v 444 := u11x0 (d16123 v h) b20 b508 (neg2 b33) b17 (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b323 : v 323 := u7x0 (d16124 v h) b17 b477 (neg2 b68) b60 b69 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b375 : v 375 := u13x0 (d16125 v h) (neg2 b25) b418 (neg2 b444) b342 b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 b476
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : ¬ v 2 := u13x0 (d16128 v h) (neg2 b323) (neg2 b444) b342 b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : ¬ v 45 := u4x3 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b41)
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d16130 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 44 ∨ ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 414 ∨ v 390 ∨ v 444 ∨ v 136 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b445 : ¬ v 445 := u4x3 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b414)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b43 : ¬ v 43 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b44)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16132 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 414 ∨ v 323 ∨ v 444 ∨ ¬ v 508 ∨ v 136 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b172 : ¬ v 172 := u12x0 (d16130 v h) (neg2 b44) (neg2 b2) (neg2 b26) (neg2 b414) b390 b444 b136 (neg2 b8) b477 (neg2 b68) b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b9 : v 9 := u8x2 (d15198 v h) b323 (neg2 b27) b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d16133 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 7 ∨ ¬ v 42 ∨ ¬ v 26 ∨ ¬ v 414 ∨ v 390 ∨ v 444 ∨ v 136 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b445 : ¬ v 445 := u4x3 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b414)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d16134 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 33 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b276 : ¬ v 276 := u3x0 h.g15.c1299 (neg2 b72) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b2 : ¬ v 2 := u14x0 (d16132 v h) b25 (neg2 b26) (neg2 b414) b323 b444 (neg2 b508) b136 (neg2 b20) (neg2 b8) b477 (neg2 b68) (neg2 b18) b476
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b172 : ¬ v 172 := u12x0 (d16133 v h) (neg2 b7) (neg2 b42) (neg2 b26) (neg2 b414) b390 b444 b136 (neg2 b8) b477 (neg2 b68) b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b89 : v 89 := u6x0 (d10007 v h) b280 b277 b276 b279 (neg2 b275)
  have b45 : ¬ v 45 := u4x3 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b42)
  have b560 : v 560 := u5x4 (d10170 v h) b44 (neg2 b341) (neg2 b89) b559
  exact u3x3 h.g33.c2888 (neg2 b560) (neg2 b63) b45

theorem d16135 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 397 ∨ v 389 ∨ ¬ v 7 ∨ ¬ v 281 ∨ v 546 ∨ ¬ v 63 ∨ v 136 ∨ v 4 ∨ ¬ v 8 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inl z))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : ¬ v 53 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b51)
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d16136 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b324 : ¬ v 324 := u3x0 h.g19.c1671 (neg2 b72) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u12x0 (d16134 v h) b33 b444 (neg2 b508) (neg2 b20) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b44 : ¬ v 44 := u10x4 (d16056 v h) (neg2 b323) (neg2 b20) (neg2 b508) (neg2 b17) b477 (neg2 b58) b60 (neg2 b18) b476
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b172 : ¬ v 172 := u11x0 (d16135 v h) b397 b389 (neg2 b7) (neg2 b281) b546 (neg2 b63) b136 b4 (neg2 b8) (neg2 b68)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : ¬ v 85 := u7x1 (d10068 v h) b3 b328 b325 b324 b327 (neg2 b323)
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d16137 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b2 : ¬ v 2 := u14x0 (d16132 v h) b25 (neg2 b26) (neg2 b414) b323 b444 (neg2 b508) b136 (neg2 b20) (neg2 b8) b477 (neg2 b68) (neg2 b18) b476
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b172 : ¬ v 172 := u12x0 (d16133 v h) (neg2 b7) (neg2 b42) (neg2 b26) (neg2 b414) b390 b444 b136 (neg2 b8) b477 (neg2 b68) b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b42)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d16138 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b33 : v 33 := u11x0 (d16136 v h) b444 (neg2 b508) (neg2 b20) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b323 : v 323 := u11x0 (d16137 v h) b444 (neg2 b508) (neg2 b20) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b44 : ¬ v 44 := u10x4 (d16056 v h) (neg2 b323) (neg2 b20) (neg2 b508) (neg2 b17) b477 (neg2 b58) b60 (neg2 b18) b476
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b37 : v 37 := u7x0 (d16054 v h) b614 b586 (neg2 b63) b34 (neg2 b281) b583
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b29 : ¬ v 29 := u4x1 h.g5.c424 (neg2 b25) (neg2 b33) (neg2 b37)
  have b172 : ¬ v 172 := u11x0 (d16135 v h) b397 b389 (neg2 b7) (neg2 b281) b546 (neg2 b63) b136 b4 (neg2 b8) (neg2 b68)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16139 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : v 444 := u10x0 (d16138 v h) (neg2 b508) (neg2 b20) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b323 : v 323 := u7x0 (d16102 v h) (neg2 b20) (neg2 b21) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d16140 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 329 ∨ ¬ v 49 ∨ ¬ v 275 ∨ v 21 ∨ v 444 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b63 : v 63 := u10x1 (d13776 v h) (neg2 b33) b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b462 : v 462 := u5x4 (d9937 v h) (neg2 b63) (neg2 b379) b21 b461
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  exact u4x4 h.g6.c536 (neg2 b33) (neg2 b37) (neg2 b49) (neg2 b53)

theorem d16141 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ v 508 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b34 : v 34 := u12x0 (d16140 v h) (neg2 b329) (neg2 b49) (neg2 b275) b21 b444 b508 (neg2 b20) (neg2 b17) (neg2 b58) (neg2 b376) (neg2 b18)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u6x6 (d14626 v h) (neg2 b275) b508 b36 b476 b33 b25

theorem d16142 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 525 ∨ ¬ v 323 ∨ v 508 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b10 : v 10 := u6x4 (d15406 v h) (neg2 b323) b3 b508 b60 b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b63 : v 63 := u5x0 (d9984 v h) (neg2 b378) b36 b526 b525
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  exact u4x4 h.g6.c542 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d16143 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b33 : v 33 := u11x0 (d16142 v h) b525 (neg2 b323) b508 b3 (neg2 b20) (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16144 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u9x0 (d16139 v h) (neg2 b20) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b323 : ¬ v 323 := u9x0 (d16143 v h) b508 (neg2 b20) (neg2 b17) (neg2 b8) (neg2 b341) (neg2 b68) b60 (neg2 b18)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b444 : v 444 := u11x1 (d16141 v h) b323 b508 b3 (neg2 b20) (neg2 b17) b477 (neg2 b68) b60 (neg2 b18) b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3104 (neg2 b64) b30
  have b608 : ¬ v 608 := u3x0 h.g38.c3401 (neg2 b64) b30
  exact u8x8 (d15559 v h) b25 b608 b580 b207 b610 b582 (neg2 b275) b206

theorem d16145 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 86 ∨ ¬ v 63 ∨ ¬ v 5 ∨ v 493 ∨ v 485 ∨ v 444 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  exact u2x2 h.g28.c2470 (neg2 b486) b50

theorem d16146 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 374 ∨ ¬ v 445 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d16147 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 323 ∨ ¬ v 445 ∨ v 444 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : v 2 := u7x0 (d16146 v h) (neg2 b172) b138 (neg2 b374) (neg2 b445) (neg2 b58) b60
  have b3 : ¬ v 3 := u15x1 (d16145 v h) (neg2 b2) (neg2 b86) (neg2 b63) (neg2 b5) b493 b485 b444 b20 (neg2 b17) (neg2 b8) (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  exact u4x4 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b414) (neg2 b445)

theorem d16148 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ v 398 ∨ v 390 ∨ v 375 ∨ ¬ v 287 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b44) (neg2 b45)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b37 : ¬ v 37 := u4x1 h.g6.c523 (neg2 b36) (neg2 b44) (neg2 b45)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b34 : v 34 := u7x2 (d13734 v h) b299 b33 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b522 : v 522 := u8x3 (d15644 v h) b43 b63 (neg2 b34) b390 (neg2 b2) (neg2 b377) b59
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d16149 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 508 ∨ v 398 ∨ v 390 ∨ v 386 ∨ v 375 ∨ ¬ v 445 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b2 : ¬ v 2 := u14x0 (d16148 v h) (neg2 b3) b508 b398 b390 b375 (neg2 b287) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b138 : ¬ v 138 := u3x1 (d10449 v h) (neg2 b414) (neg2 b445)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b172 : ¬ v 172 := u7x1 (d16146 v h) b2 b138 (neg2 b374) (neg2 b445) (neg2 b58) b60
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b44 : ¬ v 44 := u4x3 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b42)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b61 : v 61 := u9x0 (d12741 v h) b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b6 : v 6 := u6x0 (d11552 v h) b546 b543 (neg2 b85) (neg2 b61) (neg2 b287)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16150 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b508 : ¬ v 508 := u11x0 (d16147 v h) b323 (neg2 b445) b444 b20 (neg2 b17) (neg2 b8) (neg2 b68) b60 (neg2 b18) b476
  have b3 : ¬ v 3 := u14x0 (d16149 v h) b508 b398 b390 b386 b375 (neg2 b445) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b138 : ¬ v 138 := u3x1 (d10449 v h) (neg2 b414) (neg2 b445)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b172 : ¬ v 172 := u4x1 h.g41.c3724 (neg2 b137) (neg2 b414) (neg2 b445)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b61 : v 61 := u9x0 (d12741 v h) b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20
  have b27 : v 27 := u7x0 (d15561 v h) b207 b25 b610 b582 (neg2 b275) (neg2 b61)
  have b19 : v 19 := u9x0 (d6513 v h) (neg2 b61) b444 b443 b575 b20 b475 (neg2 b93) b476
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d16151 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 413 ∨ v 26 ∨ ¬ v 445 ∨ v 444 ∨ v 550 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  exact u2x2 h.g28.c2492 (neg2 b494) b53

theorem d16152 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 62 ∨ ¬ v 3 ∨ v 508 ∨ v 26 ∨ v 444 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  exact u8x8 (d15212 v h) b26 b29 b60 b508 (neg2 b58) b10 b507 b476

theorem d16153 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 27 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 6 ∨ ¬ v 413 ∨ v 26 ∨ v 444 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b548 : v 548 := u9x0 (d16001 v h) (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b413) (neg2 b58) b476
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b21 : ¬ v 21 := u12x0 (d16152 v h) b62 (neg2 b3) b508 b26 b444 b20 (neg2 b17) (neg2 b58) b60 (neg2 b18) b476
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u11x1 (d13480 v h) b27 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16154 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b323 : v 323 := u9x0 (d16150 v h) b444 (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b508 : ¬ v 508 := u12x0 (d16151 v h) (neg2 b413) b26 (neg2 b445) b444 b550 b20 (neg2 b17) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b86 : ¬ v 86 := u16x0 (d16153 v h) b27 (neg2 b3) b508 (neg2 b6) (neg2 b413) b26 b444 b20 (neg2 b17) (neg2 b8) (neg2 b341) (neg2 b58) b60 (neg2 b18) b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16155 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b323 : v 323 := u9x0 (d16150 v h) b444 (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b508 : ¬ v 508 := u12x0 (d16151 v h) (neg2 b413) b26 (neg2 b445) b444 b550 b20 (neg2 b17) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b3 : ¬ v 3 := u9x0 (d16154 v h) b444 (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b33 : v 33 := u10x6 (d16090 v h) b3 (neg2 b323) b397 (neg2 b7) (neg2 b287) b508 (neg2 b8) (neg2 b68) b60
  have b21 : ¬ v 21 := u16x0 (d16122 v h) (neg2 b375) b405 b397 b385 (neg2 b7) (neg2 b445) b20 b508 (neg2 b33) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b45 : ¬ v 45 := u4x3 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b41)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d16156 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 12 ∨ v 307 ∨ ¬ v 78 ∨ ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 305 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 35 ∨ v 293 ∨ v 390 ∨ v 306 ∨ v 62 ∨ ¬ v 8 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b38 : ¬ v 38 := u4x3 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b30 : v 30 := u6x0 (d10043 v h) (neg2 b94) b310 (neg2 b305) b307 b306
  exact u7x7 (d8029 v h) (neg2 b11) (neg2 b30) b293 (neg2 b2) (neg2 b78) (neg2 b5) b62

theorem d16157 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 307 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 305 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 35 ∨ v 293 ∨ v 584 ∨ v 612 ∨ v 323 ∨ v 242 ∨ v 241 ∨ v 306 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b36 : ¬ v 36 := u17x0 (d16156 v h) (neg2 b44) (neg2 b12) b307 (neg2 b78) (neg2 b11) (neg2 b2) (neg2 b305) (neg2 b102) (neg2 b94) (neg2 b35) b293 b390 b306 b62 (neg2 b8) (neg2 b68)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b33 : v 33 := u8x6 (d16073 v h) b36 (neg2 b275) b584 b612 b242 b241 (neg2 b341)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d16158 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 323 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b444 : v 444 := u8x0 (d16155 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b293 : ¬ v 293 := u7x5 (d15867 v h) (neg2 b508) b20 (neg2 b444) b550 b578 (neg2 b378)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b413 : ¬ v 413 := u21x0 (d16157 v h) b307 (neg2 b78) (neg2 b2) (neg2 b305) (neg2 b102) (neg2 b94) (neg2 b35) b293 b584 b612 b323 b242 b241 b306 b62 (neg2 b17) (neg2 b8) (neg2 b341) (neg2 b68) (neg2 b18)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49) (neg2 b53)

theorem d16159 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 29 ∨ v 586 ∨ v 614 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 275 ∨ v 207 ∨ v 62 ∨ ¬ v 444 ∨ ¬ v 17 ∨ ¬ v 341 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x0 h.g5.c439 (neg2 b29) (neg2 b36) (neg2 b37)
  have b27 : ¬ v 27 := u4x0 h.g5.c435 (neg2 b29) (neg2 b35) (neg2 b37)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d16160 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 281 ∨ v 508 ∨ ¬ v 275 ∨ v 207 ∨ v 62 ∨ ¬ v 444 ∨ ¬ v 17 ∨ v 477 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b63 : ¬ v 63 := u15x0 (d16159 v h) (neg2 b29) b586 b614 (neg2 b36) b33 (neg2 b275) b207 b62 (neg2 b444) (neg2 b17) (neg2 b341) (neg2 b58) (neg2 b376) (neg2 b18)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u7x7 (d15561 v h) b27 b207 b25 b610 b582 (neg2 b275) (neg2 b61)

theorem d16161 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 508 ∨ ¬ v 275 ∨ v 207 ∨ v 62 ∨ ¬ v 444 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b33 : v 33 := u13x0 (d16160 v h) (neg2 b281) b508 (neg2 b275) b207 b62 (neg2 b444) (neg2 b17) b477 (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16162 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 25 ∨ ¬ v 329 ∨ v 508 ∨ ¬ v 275 ∨ v 207 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 58 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b36 : v 36 := u6x2 (d14626 v h) (neg2 b275) b508 b476 b33 b25
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u7x7 (d15561 v h) b27 b207 b25 b610 b582 (neg2 b275) (neg2 b61)

theorem d16163 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 17 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b444 : v 444 := u8x0 (d16155 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b508 : ¬ v 508 := u9x0 (d16158 v h) b323 (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b413 : ¬ v 413 := u13x0 (d16161 v h) b508 (neg2 b275) b207 b62 (neg2 b444) (neg2 b17) (neg2 b8) b477 (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b33 : v 33 := u10x0 (d16162 v h) b25 (neg2 b329) b508 (neg2 b275) b207 (neg2 b61) b477 (neg2 b58) b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b548 : v 548 := u6x3 (d10150 v h) b21 (neg2 b299) (neg2 b86) b547 b550
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b37 : v 37 := u8x4 (d15750 v h) (neg2 b548) (neg2 b299) b614 b586 b583 (neg2 b444) b241
  exact u4x4 h.g6.c536 (neg2 b33) (neg2 b37) (neg2 b49) (neg2 b53)

theorem d16164 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 50 ∨ ¬ v 25 ∨ ¬ v 444 ∨ v 578 ∨ v 550 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b293 : ¬ v 293 := u7x5 (d15867 v h) (neg2 b508) b20 (neg2 b444) b550 b578 (neg2 b378)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  exact u2x2 h.g28.c2492 (neg2 b494) b53

theorem d16165 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b8 : v 8 := u6x0 (d16063 v h) b477 (neg2 b68) b60 b69 b476
  have b17 : v 17 := u6x0 (d16129 v h) b477 (neg2 b68) b60 b69 b476
  have b20 : ¬ v 20 := u8x0 (d16144 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b444 : v 444 := u8x0 (d16155 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b323 : v 323 := u8x0 (d16163 v h) (neg2 b17) (neg2 b8) b477 (neg2 b68) b60 (neg2 b18) b476
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b508 : ¬ v 508 := u10x0 (d16164 v h) (neg2 b50) (neg2 b25) (neg2 b444) b578 b550 b20 (neg2 b17) (neg2 b58) (neg2 b18)
  have b275 : ¬ v 275 := u13x2 (d16161 v h) (neg2 b413) b508 b207 b62 (neg2 b444) (neg2 b17) (neg2 b8) b477 (neg2 b58) (neg2 b376) (neg2 b18) b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b35 : v 35 := u8x0 (d15743 v h) b34 b586 b614 (neg2 b281) b583 (neg2 b61) b241
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  exact u8x8 (d6313 v h) b21 b136 b507 (neg2 b444) b6 b19 (neg2 b18) b10

theorem d16166 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 17 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 414 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b19 : v 19 := u3x2 h.g32.c2779 (neg2 b550) (neg2 b335)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d16167 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ v 275 ∨ ¬ v 63 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b9 : v 9 := u9x4 (d14566 v h) b275 (neg2 b379) (neg2 b378) (neg2 b63) b7 (neg2 b21) b59 (neg2 b20)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d16168 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 386 ∨ ¬ v 414 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b323 : v 323 := u11x0 (d16166 v h) b17 (neg2 b508) (neg2 b20) (neg2 b414) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b21 : ¬ v 21 := u7x0 (d16167 v h) (neg2 b2) b275 (neg2 b63) (neg2 b20) (neg2 b68) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d16169 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 582 ∨ v 4 ∨ v 28 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 374 ∨ ¬ v 508 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b445 : ¬ v 445 := u7x4 (d16146 v h) b2 (neg2 b172) b138 (neg2 b374) (neg2 b58) b60
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b207 : ¬ v 207 := u6x3 (d10352 v h) b445 b443 b444 (neg2 b477) (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b544 : v 544 := u8x1 (d13343 v h) (neg2 b414) b4 b8 b476 b475 (neg2 b378) (neg2 b85)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  exact u3x3 h.g35.c3103 (neg2 b580) (neg2 b63) b29

theorem d16170 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b17 : v 17 := u12x0 (d16168 v h) (neg2 b508) (neg2 b20) b386 (neg2 b414) (neg2 b52) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b172 : ¬ v 172 := u14x0 (d16169 v h) b582 b4 b28 (neg2 b3) b2 (neg2 b374) (neg2 b508) b8 b444 (neg2 b477) (neg2 b58) b60 b476
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b51 : ¬ v 51 := u5x1 (d15805 v h) (neg2 b374) (neg2 b287) (neg2 b52) (neg2 b293)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d16172 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 429 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 379 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d16173 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 554 ∨ v 281 ∨ v 28 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 63 ∨ ¬ v 293 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b552 : v 552 := u6x2 (d4164 v h) b28 b554 (neg2 b293) (neg2 b378) (neg2 b87)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b29 : v 29 := u3x2 h.g32.c2806 (neg2 b552) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u7x7 (d14989 v h) b281 (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60

theorem d16174 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 65 ∨ v 333 ∨ ¬ v 275 ∨ v 331 ∨ v 49 ∨ v 330 ∨ ¬ v 329 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b564 : ¬ v 564 := u3x0 h.g33.c2931 (neg2 b65) b55
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  exact u8x8 (d15874 v h) (neg2 b275) b333 b564 b620 b331 b49 b330 (neg2 b329)

theorem d16175 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 323 ∨ v 331 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 426 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b207 : ¬ v 207 := u10x0 (d16173 v h) b554 b281 b28 (neg2 b25) (neg2 b3) (neg2 b63) (neg2 b293) (neg2 b58) b60
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b55 : v 55 := u8x0 (d16174 v h) (neg2 b65) b333 (neg2 b275) b331 b49 b330 (neg2 b329)
  have b33 : v 33 := u8x4 (d11009 v h) (neg2 b323) (neg2 b55) (neg2 b63) (neg2 b53) (neg2 b65) (neg2 b102) (neg2 b275)
  have b37 : ¬ v 37 := u4x0 h.g6.c556 (neg2 b39) (neg2 b53) (neg2 b55)
  have b36 : ¬ v 36 := u4x0 h.g6.c553 (neg2 b39) (neg2 b52) (neg2 b55)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u7x7 (d15799 v h) b34 b37 (neg2 b63) (neg2 b329) b583 b36 (neg2 b293)

theorem d16176 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 25 ∨ v 26 ∨ ¬ v 17 ∨ v 341 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d16177 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 87 ∨ ¬ v 62 ∨ v 554 ∨ ¬ v 293 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b552 : v 552 := u6x2 (d4164 v h) b28 b554 (neg2 b293) (neg2 b378) (neg2 b87)
  exact u3x3 h.g32.c2805 (neg2 b552) (neg2 b62) b28

theorem d16178 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 172 ∨ ¬ v 62 ∨ v 421 ∨ v 554 ∨ v 548 ∨ ¬ v 375 ∨ v 389 ∨ ¬ v 74 ∨ ¬ v 20 ∨ ¬ v 414 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ v 547 ∨ v 443 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 59 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b445 : v 445 := u6x0 (d10352 v h) b443 b444 (neg2 b207) (neg2 b477) (neg2 b172)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b28 : v 28 := u6x0 (d16177 v h) (neg2 b87) (neg2 b62) b554 (neg2 b293) (neg2 b378)
  have b19 : ¬ v 19 := u4x0 h.g3.c322 (neg2 b20) (neg2 b27) (neg2 b28)
  have b51 : ¬ v 51 := u4x2 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b52)
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d16179 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 582 ∨ ¬ v 293 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  exact u6x6 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94) b580

theorem d16180 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 33 ∨ ¬ v 62 ∨ v 25 ∨ v 421 ∨ v 582 ∨ v 554 ∨ v 548 ∨ ¬ v 375 ∨ v 389 ∨ ¬ v 323 ∨ v 337 ∨ v 325 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 414 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ v 579 ∨ v 547 ∨ v 443 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 59 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u20x0 (d16178 v h) (neg2 b172) (neg2 b62) b421 b554 b548 (neg2 b375) b389 (neg2 b74) (neg2 b20) (neg2 b414) (neg2 b52) b444 (neg2 b477) b547 b443 (neg2 b378) (neg2 b377) b59 b60
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b90 : v 90 := u6x0 (d10063 v h) b328 b325 b324 b327 (neg2 b323)
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b35 : ¬ v 35 := u4x0 h.g6.c546 (neg2 b36) (neg2 b51) (neg2 b52)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b28 : v 28 := u6x0 (d16179 v h) (neg2 b94) (neg2 b62) b582 (neg2 b293) b579
  have b27 : ¬ v 27 := u4x0 h.g5.c490 (neg2 b28) (neg2 b51) (neg2 b52)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u7x4 (d10080 v h) b19 (neg2 b86) b340 b337 b339 b336
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d16181 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 62 ∨ v 421 ∨ v 582 ∨ v 576 ∨ ¬ v 375 ∨ v 389 ∨ ¬ v 508 ∨ ¬ v 414 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ v 579 ∨ v 443 ∨ v 575 ∨ ¬ v 377 ∨ v 59 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b28 : v 28 := u6x0 (d16179 v h) (neg2 b94) (neg2 b62) b582 (neg2 b293) b579
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b51 : ¬ v 51 := u4x2 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b52)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  exact u5x5 (d7728 v h) (neg2 b359) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)

theorem d16182 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 26 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b17 : v 17 := u12x0 (d16168 v h) (neg2 b508) (neg2 b20) b386 (neg2 b414) (neg2 b52) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b323 : v 323 := u10x0 (d16170 v h) (neg2 b508) (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b275 : ¬ v 275 := u13x0 (d16175 v h) (neg2 b3) (neg2 b323) b331 (neg2 b17) (neg2 b508) (neg2 b20) (neg2 b426) (neg2 b477) (neg2 b58) b60 (neg2 b18) b476
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b21 : ¬ v 21 := u7x0 (d16167 v h) (neg2 b2) b275 (neg2 b63) (neg2 b20) (neg2 b68) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b62 : v 62 := u7x0 (d16176 v h) b25 b26 (neg2 b17) b341 (neg2 b376) (neg2 b18)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b173 : ¬ v 173 := u19x0 (d16181 v h) (neg2 b62) b421 b582 b576 (neg2 b375) b389 (neg2 b508) (neg2 b414) (neg2 b52) b444 (neg2 b477) b579 b443 b575 (neg2 b377) b59 b60 b476
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  exact u28x28 (d16180 v h) (neg2 b172) b33 (neg2 b62) b25 b421 b582 b554 b548 (neg2 b375) b389 (neg2 b323) b337 b325 (neg2 b508) (neg2 b20) (neg2 b414) (neg2 b52) b444 (neg2 b477) b579 b547 b443 b475 (neg2 b378) (neg2 b377) b59 b60 b476

theorem d16183 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 580 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u5x5 (d15967 v h) (neg2 b580) (neg2 b40) (neg2 b66) (neg2 b37) (neg2 b63)

theorem d16185 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 329 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d16186 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b17 : v 17 := u12x0 (d16168 v h) (neg2 b508) (neg2 b20) b386 (neg2 b414) (neg2 b52) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b323 : v 323 := u10x0 (d16170 v h) (neg2 b508) (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b614 : ¬ v 614 := u5x0 (d16185 v h) (neg2 b323) (neg2 b17) (neg2 b329) (neg2 b18)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b25 : v 25 := u11x0 (d16182 v h) b26 (neg2 b508) (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b207 : ¬ v 207 := u10x0 (d16173 v h) b554 b281 b28 (neg2 b25) (neg2 b3) (neg2 b63) (neg2 b293) (neg2 b58) b60
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b612 : ¬ v 612 := u3x0 (d16183 v h) (neg2 b580) (neg2 b508)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b56 : ¬ v 56 := u4x3 h.g6.c501 (neg2 b29) (neg2 b32) (neg2 b53)
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  exact u2x2 h.g26.c2273 (neg2 b442) b56

theorem d16187 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 554 ∨ v 28 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 63 ∨ ¬ v 293 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b552 : v 552 := u6x2 (d4164 v h) b28 b554 (neg2 b293) (neg2 b378) (neg2 b87)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b29 : v 29 := u3x2 h.g32.c2806 (neg2 b552) (neg2 b63)
  have b9 : v 9 := u5x1 (d4125 v h) b5 (neg2 b87) (neg2 b29) (neg2 b172)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d16188 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 20 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b17 : v 17 := u12x0 (d16168 v h) (neg2 b508) (neg2 b20) b386 (neg2 b414) (neg2 b52) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b323 : v 323 := u10x0 (d16170 v h) (neg2 b508) (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b275 : ¬ v 275 := u13x0 (d16175 v h) (neg2 b3) (neg2 b323) b331 (neg2 b17) (neg2 b508) (neg2 b20) (neg2 b426) (neg2 b477) (neg2 b58) b60 (neg2 b18) b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b614 : ¬ v 614 := u5x0 (d16185 v h) (neg2 b323) (neg2 b17) (neg2 b329) (neg2 b18)
  have b26 : v 26 := u10x0 (d16186 v h) (neg2 b508) (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b207 : ¬ v 207 := u8x0 (d16187 v h) b554 b28 (neg2 b26) (neg2 b2) (neg2 b63) (neg2 b293) (neg2 b68)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d16183 v h) (neg2 b580) (neg2 b508)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b56 : ¬ v 56 := u4x3 h.g6.c501 (neg2 b29) (neg2 b32) (neg2 b53)
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  exact u2x2 h.g24.c2147 (neg2 b410) b56

theorem d16189 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 17 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d16191 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ v 397 ∨ ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d16192 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 26 ∨ v 25 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 341 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d16193 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 586 ∨ v 36 ∨ v 614 ∨ v 241 ∨ ¬ v 293 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b584 : ¬ v 584 := u3x0 h.g36.c3143 (neg2 b62) b36
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10220 v h) b36 (neg2 b293) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d16194 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 62 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 341 ∨ ¬ v 379 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b26 : v 26 := u7x1 (d16192 v h) b62 b25 (neg2 b34) (neg2 b33) b341 (neg2 b376)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  exact u2x2 h.g28.c2489 (neg2 b493) b45

theorem d16195 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 508 ∨ ¬ v 20 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u10x0 (d16189 v h) b17 b508 (neg2 b20) (neg2 b52) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b206 : ¬ v 206 := u4x1 h.g40.c3636 (neg2 b68) (neg2 b375) (neg2 b477)
  have b241 : ¬ v 241 := u2x0 (d10445 v h) b206
  have b21 : ¬ v 21 := u7x0 (d16191 v h) (neg2 b2) b397 (neg2 b20) (neg2 b52) (neg2 b68) (neg2 b18)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b62 : ¬ v 62 := u7x0 (d16193 v h) b586 b36 b614 b241 (neg2 b293) b583
  have b25 : v 25 := u11x0 (d16194 v h) b62 (neg2 b10) (neg2 b9) (neg2 b34) (neg2 b33) (neg2 b2) (neg2 b3) b341 (neg2 b379) (neg2 b376)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b61 : ¬ v 61 := u8x5 (d15851 v h) b35 b586 b614 b36 b583 (neg2 b293) b241
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d16196 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 7 ∨ ¬ v 374 ∨ v 21 ∨ v 514 ∨ v 508 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b5 : v 5 := u7x1 (d15167 v h) (neg2 b374) b21 b443 b508 b444 b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  exact u10x10 (d13452 v h) (neg2 b347) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)

theorem d16197 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 514 ∨ v 418 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 414 ∨ v 444 ∨ ¬ v 293 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inl z))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : v 33 := u9x0 (d16196 v h) (neg2 b7) (neg2 b374) b21 b514 b508 (neg2 b20) b444 (neg2 b68)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b63 : v 63 := u10x1 (d13776 v h) (neg2 b33) b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  exact u9x9 (d15837 v h) b508 b36 (neg2 b63) (neg2 b3) b583 b507 (neg2 b414) (neg2 b293) (neg2 b33)

theorem d16198 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 614 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 329 ∨ ¬ v 52 ∨ v 8 ∨ v 444 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b21 : ¬ v 21 := u7x0 (d16191 v h) (neg2 b2) b397 (neg2 b20) (neg2 b52) (neg2 b68) (neg2 b18)
  have b34 : ¬ v 34 := u11x0 (d13515 v h) b508 (neg2 b378) b7 (neg2 b20) b476 b475 b507 (neg2 b17) (neg2 b18) b59
  have b36 : v 36 := u9x0 (d13517 v h) b34 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b53 : ¬ v 53 := u4x3 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52)
  have b462 : v 462 := u5x4 (d9937 v h) (neg2 b63) (neg2 b379) b21 b461
  exact u2x2 h.g27.c2366 (neg2 b462) b53

theorem d16199 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 275 ∨ ¬ v 323 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  exact u4x4 (d10463 v h) (neg2 b323) b33 b509 b508

theorem d16200 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u9x0 (d16188 v h) (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b17 : v 17 := u9x0 (d16195 v h) b508 (neg2 b20) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b323 : v 323 := u12x0 (d16197 v h) b514 b418 (neg2 b17) b508 (neg2 b20) (neg2 b414) b444 (neg2 b293) (neg2 b68) b60 (neg2 b18)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b614 : ¬ v 614 := u5x0 (d16185 v h) (neg2 b323) (neg2 b17) (neg2 b329) (neg2 b18)
  have b275 : v 275 := u13x0 (d16198 v h) b614 (neg2 b17) b508 (neg2 b20) (neg2 b329) (neg2 b52) b8 b444 (neg2 b68) b60 (neg2 b18) b476
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b21 : ¬ v 21 := u8x0 (d16172 v h) b429 (neg2 b3) (neg2 b17) (neg2 b20) (neg2 b52) (neg2 b379) b60
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b63 : v 63 := u10x1 (d13776 v h) (neg2 b33) b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  exact u9x9 (d15837 v h) b508 b36 (neg2 b63) (neg2 b3) b583 b507 (neg2 b414) (neg2 b293) (neg2 b33)

theorem d16201 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 21 ∨ v 429 ∨ v 333 ∨ ¬ v 7 ∨ v 243 ∨ v 242 ∨ v 138 ∨ v 330 ∨ v 241 ∨ ¬ v 426 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d16202 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 429 ∨ v 333 ∨ v 26 ∨ ¬ v 7 ∨ v 398 ∨ v 243 ∨ ¬ v 86 ∨ v 242 ∨ v 138 ∨ v 330 ∨ v 241 ∨ v 390 ∨ v 20 ∨ ¬ v 426 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b9 : ¬ v 9 := u14x0 (d16201 v h) (neg2 b21) b429 b333 (neg2 b7) b243 b242 b138 b330 b241 (neg2 b426) (neg2 b58) b60 (neg2 b18)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b62 : v 62 := u5x0 (d9952 v h) (neg2 b376) b485 b26 b486
  have b19 : v 19 := u8x5 (d9525 v h) b20 (neg2 b86) (neg2 b62) b476 b443 b547 b475
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d16203 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 414 ∨ v 444 ∨ ¬ v 293 ∨ v 547 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b19 : v 19 := u8x7 (d5860 v h) (neg2 b293) b20 (neg2 b86) b548 b444 b547 b443
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d16204 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 323 ∨ ¬ v 21 ∨ v 243 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 242 ∨ v 138 ∨ v 330 ∨ v 241 ∨ v 390 ∨ v 20 ∨ ¬ v 426 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  exact u19x19 (d16202 v h) (neg2 b21) b429 b333 b26 (neg2 b7) b398 b243 (neg2 b86) b242 b138 b330 b241 b390 b20 (neg2 b426) (neg2 b68) b60 (neg2 b18) b476

theorem d16205 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 508 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b20 : ¬ v 20 := u8x0 (d16200 v h) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u8x0 (d16203 v h) (neg2 b86) b20 (neg2 b414) b444 (neg2 b293) b547 b443
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b26 : v 26 := u18x0 (d16204 v h) b323 (neg2 b21) b243 (neg2 b94) (neg2 b86) b242 b138 b330 b241 b390 b20 (neg2 b426) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d16206 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : ¬ v 20 := u8x0 (d16200 v h) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u8x0 (d16203 v h) (neg2 b86) b20 (neg2 b414) b444 (neg2 b293) b547 b443
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b323 : v 323 := u9x0 (d16205 v h) (neg2 b508) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16207 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 275 ∨ v 508 ∨ ¬ v 414 ∨ ¬ v 329 ∨ v 507 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d16208 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 21 ∨ v 241 ∨ v 26 ∨ ¬ v 7 ∨ v 398 ∨ v 375 ∨ v 508 ∨ v 486 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 293 ∨ v 583 ∨ v 507 ∨ ¬ v 379 ∨ v 373 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b62 : v 62 := u5x0 (d9952 v h) (neg2 b376) b485 b26 b486
  exact u7x7 (d16193 v h) (neg2 b62) b586 b36 b614 b241 (neg2 b293) b583

end Cached8101.AsymSevenEight
