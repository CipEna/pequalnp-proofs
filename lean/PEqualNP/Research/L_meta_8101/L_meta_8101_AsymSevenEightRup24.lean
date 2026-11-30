import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup23

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13206 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 34 ∨ ¬ v 69 ∨ ¬ v 22 ∨ v 543 ∨ v 208 ∨ ¬ v 59 ∨ v 476 ∨ v 539 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b608 : v 608 := u16x1 (d13204 v h) b477 (neg2 b34) (neg2 b22) b543 b208 (neg2 b59) b476 b539 (neg2 b33) b509 b17 b7 b18 (neg2 b60) (neg2 b69)
  have b25 : v 25 := u3x2 h.g38.c3396 (neg2 b608) (neg2 b59)
  have b26 : v 26 := u3x2 h.g38.c3397 (neg2 b608) (neg2 b60)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d13207 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 208 ∨ v 58 ∨ ¬ v 59 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b293 : ¬ v 293 := u21x0 (d13205 v h) b544 b596 (neg2 b34) b8 b508 b475 b507 (neg2 b36) b58 b476 (neg2 b378) b509 b17 b7 (neg2 b93) (neg2 b85) (neg2 b2) b576 b444 (neg2 b73)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u15x15 (d13206 v h) b477 (neg2 b34) (neg2 b69) (neg2 b22) b543 b208 (neg2 b59) b476 b539 (neg2 b33) b509 b17 b7 b18 (neg2 b60)

theorem d13208 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b208 : ¬ v 208 := u9x0 (d13202 v h) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b34 : ¬ v 34 := u13x0 (d13207 v h) b208 b58 (neg2 b59) b476 (neg2 b378) (neg2 b33) b509 b17 b7 b18 (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b20 : v 20 := u17x0 (d13136 v h) b612 (neg2 b59) (neg2 b29) b508 b475 (neg2 b378) b476 b507 b509 b17 (neg2 b93) b207 b576 b444 (neg2 b102) b206
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b92 : v 92 := u12x3 (d12371 v h) b413 b114 b414 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  exact u13x13 (d13137 v h) b35 b23 (neg2 b20) b612 b508 (neg2 b36) b507 b509 b17 (neg2 b93) b576 b444 (neg2 b102)

theorem d13209 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 8 ∨ ¬ v 208 ∨ v 373 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b26 : v 26 := u14x7 (d13145 v h) b4 b8 b373 (neg2 b378) b475 (neg2 b20) (neg2 b94) b443 b575 b7 b18 (neg2 b60) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b298 : v 298 := u13x5 (d13154 v h) b8 b544 b4 b373 (neg2 b378) b297 b475 b476 b7 (neg2 b137) b294 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b98 : ¬ v 98 := u3x1 h.g16.c1462 (neg2 b298) b7
  have b61 : ¬ v 61 := u3x1 h.g31.c2681 (neg2 b540) b5
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b275 : v 275 := u12x0 (d13155 v h) (neg2 b377) b59 b373 (neg2 b378) b5 (neg2 b20) b17 b7 (neg2 b93) b576 b444
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d13210 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 208 ∨ v 373 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b34 : ¬ v 34 := u12x0 (d13209 v h) b8 (neg2 b208) b373 b476 (neg2 b378) (neg2 b33) b17 b7 b18 (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u7x7 (d13191 v h) b578 (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576

theorem d13211 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 59 ∨ v 544 ∨ v 4 ∨ v 346 ∨ ¬ v 8 ∨ v 345 ∨ ¬ v 20 ∨ v 373 ∨ ¬ v 378 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ v 342 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b6 : v 6 := u12x4 (d12993 v h) b443 b544 b4 b373 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  exact u4x4 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d13212 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 298 ∨ ¬ v 208 ∨ v 373 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ v 576 ∨ v 444 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b375 : v 375 := u8x1 (d12839 v h) b7 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u3x3 h.g35.c3074 (neg2 b578) (neg2 b323) b17

theorem d13213 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b373 : ¬ v 373 := u8x0 (d13208 v h) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b8 : v 8 := u10x0 (d13210 v h) (neg2 b208) b373 b476 (neg2 b378) (neg2 b33) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b477 : ¬ v 477 := u11x0 (d13212 v h) b298 (neg2 b208) b373 b17 b7 (neg2 b173) b576 b444 b294 (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b6 : v 6 := u12x4 (d12993 v h) b443 b544 b4 b373 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  exact u4x4 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d13214 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b373 : ¬ v 373 := u8x0 (d13208 v h) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d13213 v h) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b374 : ¬ v 374 := u10x0 (d13158 v h) (neg2 b347) (neg2 b29) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u7x3 (d13191 v h) b578 (neg2 b445) (neg2 b477) b575 (neg2 b93) b576
  exact u8x8 (d5726 v h) (neg2 b329) b443 b444 b18 b475 b476 b26 b27

theorem d13215 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b476 : v 476 := u7x0 (d13214 v h) (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b34 : v 34 := u7x0 (d13128 v h) b411 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b79 : v 79 := u10x3 (d13127 v h) (neg2 b34) (neg2 b33) b411 b8 (neg2 b26) (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  exact u10x10 (d13162 v h) (neg2 b79) (neg2 b378) b373 b328 b280 b17 b7 b18 (neg2 b60) (neg2 b69)

theorem d13216 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 539 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 307 ∨ v 540 ∨ v 343 ∨ v 475 ∨ v 58 ∨ ¬ v 33 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b346 : v 346 := u7x6 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b345
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b98 : ¬ v 98 := u3x1 h.g20.c1834 (neg2 b346) b7
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b30 : v 30 := u6x0 (d10043 v h) (neg2 b94) b310 (neg2 b305) b307 b306
  have b96 : v 96 := u5x0 (d10042 v h) b310 (neg2 b305) b307 b306
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b46 : ¬ v 46 := u4x3 h.g5.c464 (neg2 b27) (neg2 b30) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b127 : ¬ v 127 := u2x0 h.g8.c705 b46
  exact u6x6 (d9800 v h) b58 (neg2 b76) b127 b128 b129 b41

theorem d13217 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b378 : ¬ v 378 := u6x0 (d13215 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b477 : v 477 := u18x0 (d13216 v h) b539 (neg2 b36) (neg2 b208) b307 b540 b343 b475 b58 (neg2 b33) b17 b7 (neg2 b173) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b364 : v 364 := u5x1 (d10105 v h) b90 (neg2 b359) b361 b360
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  exact u3x3 h.g22.c1975 (neg2 b364) (neg2 b102) b39

theorem d13218 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 208 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b378 : ¬ v 378 := u6x0 (d13215 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : ¬ v 34 := u8x0 (d13217 v h) (neg2 b36) (neg2 b208) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b477 : v 477 := u18x0 (d13216 v h) b539 (neg2 b36) (neg2 b208) b307 b540 b343 b475 b58 (neg2 b33) b17 b7 (neg2 b173) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  exact u11x11 (d13212 v h) (neg2 b477) b298 (neg2 b208) b373 b17 b7 (neg2 b173) b576 b444 b294 (neg2 b84)

theorem d13219 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u6x0 (d13215 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b36 : ¬ v 36 := u7x0 (d13218 v h) (neg2 b208) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13220 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 542 ∨ v 310 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 22 ∨ v 164 ∨ v 346 ∨ ¬ v 36 ∨ v 307 ∨ v 540 ∨ v 343 ∨ v 475 ∨ v 78 ∨ ¬ v 33 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b293 : ¬ v 293 := u6x1 (d10128 v h) b7 b542 b540 b539 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b96 : v 96 := u5x0 (d10042 v h) b310 (neg2 b305) b307 b306
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b163 : ¬ v 163 := u2x0 h.g9.c845 (neg2 b96)
  have b345 : v 345 := u7x5 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b346
  have b44 : v 44 := u3x2 h.g20.c1832 (neg2 b345) (neg2 b96)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d13221 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b378 : ¬ v 378 := u6x0 (d13215 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u6x0 (d13219 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b34 : ¬ v 34 := u19x0 (d13220 v h) b542 b310 (neg2 b20) b476 (neg2 b22) b164 b346 (neg2 b36) b307 b540 b343 b475 b78 (neg2 b33) b7 (neg2 b2) (neg2 b60) (neg2 b84)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13222 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 22 ∨ ¬ v 29 ∨ v 119 ∨ v 243 ∨ v 79 ∨ v 58 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x5 (d9793 v h) b58 (neg2 b74) b119 b117 b25
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d13223 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u6x0 (d13215 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b208 : ¬ v 208 := u6x0 (d13219 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b476 : v 476 := u6x0 (d13221 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u12x0 (d13222 v h) (neg2 b26) (neg2 b22) (neg2 b29) b119 b243 b79 b58 (neg2 b33) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b50 : ¬ v 50 := u13x0 (d13164 v h) (neg2 b347) b375 b374 b349 (neg2 b29) b243 b373 (neg2 b476) (neg2 b26) b18 (neg2 b60) (neg2 b69)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  exact u10x10 (d13165 v h) b34 b518 (neg2 b347) b379 (neg2 b22) b9 b540 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13224 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 539 ∨ ¬ v 34 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 208 ∨ ¬ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b80 : v 80 := u6x0 (d9856 v h) (neg2 b57) b7 b213 b212 b214
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b19 : ¬ v 19 := u10x2 (d7191 v h) (neg2 b36) (neg2 b24) b443 (neg2 b20) b508 (neg2 b102) b612 (neg2 b377) b444
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b5 : v 5 := u11x3 (d11999 v h) b22 b539 b11 b58 b17 b575 b19 (neg2 b84) b339 (neg2 b59)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d13225 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 27 ∨ v 475 ∨ v 476 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u7x7 (d13191 v h) b578 (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576

theorem d13226 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 33 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b375 : ¬ v 375 := u9x0 (d13225 v h) (neg2 b27) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u14x4 (d13141 v h) (neg2 b208) (neg2 b20) b475 b58 (neg2 b36) b476 b33 b17 b7 (neg2 b173) b124 (neg2 b60) (neg2 b84)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b34 : ¬ v 34 := u16x2 (d13224 v h) (neg2 b373) b539 (neg2 b36) b33 (neg2 b208) (neg2 b509) b17 b7 (neg2 b93) (neg2 b2) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b21 : v 21 := u8x3 (d12304 v h) (neg2 b59) (neg2 b299) (neg2 b614) b17 (neg2 b36) (neg2 b20) (neg2 b93)
  have b586 : ¬ v 586 := u3x0 h.g36.c3162 (neg2 b365) b40
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b9 : v 9 := u11x1 (d12281 v h) (neg2 b114) (neg2 b299) b37 (neg2 b365) b583 b584 (neg2 b36) (neg2 b20) b242 b241
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b293 : ¬ v 293 := u6x1 (d10128 v h) b7 b542 b540 b539 (neg2 b84)
  have b477 : v 477 := u10x2 (d13187 v h) b22 (neg2 b305) (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13227 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b375 : ¬ v 375 := u9x0 (d13225 v h) (neg2 b27) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b36 : ¬ v 36 := u7x0 (d13226 v h) b33 (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b24 : v 24 := u9x0 (d12458 v h) (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)
  have b445 : ¬ v 445 := u5x0 (d8210 v h) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)
  have b540 : v 540 := u8x0 (d12541 v h) b542 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b22 : ¬ v 22 := u4x0 h.g4.c363 (neg2 b24) (neg2 b38) (neg2 b40)
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b305 : ¬ v 305 := u10x1 (d13187 v h) b22 b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b34 : ¬ v 34 := u8x1 (d13069 v h) (neg2 b373) (neg2 b64) b123 b33 (neg2 b2) b124 (neg2 b75)
  have b4 : ¬ v 4 := u10x3 (d13068 v h) b34 (neg2 b64) b411 (neg2 b378) (neg2 b509) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d13228 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 59 ∨ v 1 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 475 ∨ v 476 ∨ ¬ v 20 ∨ ¬ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13229 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b33 : v 33 := u6x0 (d13227 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : v 373 := u10x2 (d13210 v h) b8 (neg2 b208) b476 (neg2 b378) (neg2 b33) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b477 : v 477 := u15x0 (d13228 v h) (neg2 b59) b1 (neg2 b36) (neg2 b27) b475 b476 (neg2 b20) (neg2 b509) b17 b7 (neg2 b93) b576 b444 (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3120 (neg2 b353) b30
  exact u6x6 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94) b580

theorem d13230 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u6x0 (d13227 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b378 : ¬ v 378 := u8x0 (d13229 v h) (neg2 b34) (neg2 b36) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b477 : v 477 := u18x0 (d13216 v h) b539 (neg2 b36) (neg2 b208) b307 b540 b343 b475 b58 (neg2 b33) b17 b7 (neg2 b173) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b364 : v 364 := u5x1 (d10105 v h) b90 (neg2 b359) b361 b360
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  exact u3x3 h.g22.c1975 (neg2 b364) (neg2 b102) b39

theorem d13231 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 543 ∨ v 411 ∨ ¬ v 373 ∨ v 539 ∨ v 34 ∨ v 158 ∨ ¬ v 36 ∨ ¬ v 33 ∨ ¬ v 27 ∨ v 475 ∨ v 476 ∨ ¬ v 20 ∨ ¬ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 159 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b540 : v 540 := u20x3 (d13196 v h) b477 b413 b34 b158 b8 (neg2 b36) (neg2 b27) b475 (neg2 b20) b476 b539 b17 b7 (neg2 b93) b576 b444 b159 (neg2 b75) (neg2 b84)
  have b1 : v 1 := u15x2 (d13228 v h) b477 (neg2 b59) (neg2 b36) (neg2 b27) b475 b476 (neg2 b20) (neg2 b509) b17 b7 (neg2 b93) b576 b444 (neg2 b84)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b544 : ¬ v 544 := u9x3 (d11837 v h) b413 b414 (neg2 b33) b411 b158 (neg2 b3) b159 (neg2 b59)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d13232 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u7x0 (d13230 v h) (neg2 b36) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u6x0 (d13227 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b373 : v 373 := u10x2 (d13210 v h) b8 (neg2 b208) b476 (neg2 b378) (neg2 b33) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b477 : v 477 := u24x0 (d13231 v h) b543 b411 (neg2 b373) b539 b34 b158 (neg2 b36) (neg2 b33) (neg2 b27) b475 b476 (neg2 b20) (neg2 b509) b17 b7 (neg2 b93) (neg2 b3) (neg2 b85) b576 b444 b159 (neg2 b75) (neg2 b84)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b544 : ¬ v 544 := u9x3 (d11837 v h) b413 b414 (neg2 b33) b411 b158 (neg2 b3) b159 (neg2 b59)
  exact u6x6 (d10141 v h) b6 (neg2 b287) b546 b544 b543 (neg2 b85)

theorem d13233 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u6x0 (d13227 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : ¬ v 34 := u7x0 (d13230 v h) (neg2 b36) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b378 : ¬ v 378 := u7x0 (d13232 v h) (neg2 b36) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b477 : v 477 := u20x0 (d13196 v h) b413 b34 b540 b158 b8 (neg2 b36) (neg2 b27) b475 (neg2 b20) b476 b539 b17 b7 (neg2 b93) b576 b444 b159 (neg2 b75) (neg2 b84)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b298 : v 298 := u11x1 (d13212 v h) (neg2 b477) (neg2 b208) b373 b17 b7 (neg2 b173) b576 b444 b294 (neg2 b84)
  exact u3x3 h.g16.c1462 (neg2 b298) (neg2 b98) b7

theorem d13234 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 90 ∨ ¬ v 34 ∨ v 543 ∨ v 620 ∨ v 411 ∨ v 619 ∨ v 58 ∨ v 598 ∨ v 542 ∨ v 595 ∨ v 539 ∨ ¬ v 378 ∨ v 36 ∨ ¬ v 33 ∨ v 128 ∨ ¬ v 27 ∨ v 475 ∨ v 476 ∨ ¬ v 20 ∨ ¬ v 509 ∨ v 17 ∨ v 333 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b98 : ¬ v 98 := u6x2 (d10240 v h) b11 (neg2 b305) b595 b596 b598
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b127 : ¬ v 127 := u2x0 h.g8.c705 b46
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b41 : v 41 := u6x5 (d9800 v h) b58 (neg2 b76) b127 b128 b129
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b41) (neg2 b44)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d13235 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u6x0 (d13233 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b620 : ¬ v 620 := u2x0 h.g39.c3519 (neg2 b83)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b619 : ¬ v 619 := u2x0 h.g39.c3510 (neg2 b83)
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : v 33 := u6x0 (d13227 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b373 : ¬ v 373 := u32x0 (d13234 v h) b90 (neg2 b34) b543 b620 b411 b619 b58 b598 b542 b595 b539 (neg2 b378) b36 (neg2 b33) b128 (neg2 b27) b475 b476 (neg2 b20) (neg2 b509) b17 b333 (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b8 : v 8 := u12x1 (d13209 v h) (neg2 b34) (neg2 b208) b373 b476 (neg2 b378) (neg2 b33) b17 b7 b18 (neg2 b60) (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b59 : v 59 := u19x1 (d13211 v h) (neg2 b341) b544 b4 b346 (neg2 b8) b345 (neg2 b20) b373 (neg2 b378) b17 b7 (neg2 b93) b576 b444 (neg2 b137) b18 b342 (neg2 b69)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d13236 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b33 : v 33 := u6x0 (d13227 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u6x0 (d13233 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b34 : ¬ v 34 := u6x0 (d13235 v h) (neg2 b208) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d13237 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 378 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 34 ∨ v 33 ∨ v 114 ∨ v 475 ∨ ¬ v 36 ∨ ¬ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b20 : v 20 := u10x8 (d12786 v h) b576 b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 (neg2 b93)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b65 : ¬ v 65 := u3x1 h.g23.c2054 (neg2 b373) b13
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b568 : ¬ v 568 := u2x0 h.g34.c2974 b65
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b570 : v 570 := u6x2 (d10185 v h) b7 (neg2 b293) b567 b568 (neg2 b91)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13238 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 477 ∨ v 476 ∨ v 475 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b27 : ¬ v 27 := u9x1 (d13225 v h) (neg2 b375) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13239 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 34 ∨ v 33 ∨ v 114 ∨ v 475 ∨ ¬ v 36 ∨ ¬ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b375 : ¬ v 375 := u9x0 (d13238 v h) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b576 b444
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b373 : ¬ v 373 := u18x0 (d13237 v h) (neg2 b378) (neg2 b477) b476 (neg2 b34) b33 b114 b475 (neg2 b36) (neg2 b509) b17 b7 (neg2 b173) (neg2 b2) b576 b444 (neg2 b102) (neg2 b60)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d13240 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 34 ∨ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b375 : ¬ v 375 := u9x0 (d13238 v h) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b576 b444
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b378 : ¬ v 378 := u17x0 (d13239 v h) (neg2 b477) b476 (neg2 b34) b33 b114 b475 (neg2 b36) (neg2 b509) b17 b7 (neg2 b173) (neg2 b2) b576 b444 (neg2 b102) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 h.g16.c1455 (neg2 b297) b7
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d13241 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 34 ∨ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b476 : v 476 := u7x0 (d13240 v h) (neg2 b34) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b79 : ¬ v 79 := u10x0 (d13162 v h) (neg2 b378) b373 b328 b280 b17 b7 b18 (neg2 b60) (neg2 b69)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d13242 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b476 : v 476 := u7x0 (d13240 v h) (neg2 b34) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b378 : ¬ v 378 := u7x0 (d13241 v h) (neg2 b34) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b91 : ¬ v 91 := u3x1 h.g17.c1500 (neg2 b303) b9
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d13243 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 378 ∨ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u6x0 (d13242 v h) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b375 : ¬ v 375 := u9x0 (d13238 v h) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b576 b444
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b20 : v 20 := u10x8 (d12786 v h) b576 b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 (neg2 b93)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b92 : v 92 := u12x3 (d12371 v h) b413 b114 b414 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b1 : v 1 := u5x0 (d11868 v h) b542 b305 (neg2 b84) (neg2 b59)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13244 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u6x0 (d13242 v h) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b476 : v 476 := u7x0 (d13243 v h) (neg2 b378) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b394 : v 394 := u5x3 (d9719 v h) (neg2 b62) (neg2 b378) b393 b7
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b4 : v 4 := u7x0 (d10071 v h) (neg2 b85) b334 b331 (neg2 b329) b333 b330
  exact u4x4 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3) (neg2 b4)

theorem d13245 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b378 : ¬ v 378 := u6x0 (d13244 v h) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b91 : ¬ v 91 := u3x1 h.g16.c1455 (neg2 b297) b7
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  exact u2x2 h.g8.c692 (neg2 b123) b91

theorem d13246 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b34 : ¬ v 34 := u6x0 (d13242 v h) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u6x0 (d13244 v h) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b476 : v 476 := u6x0 (d13245 v h) b33 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b347 : ¬ v 347 := u18x0 (d13166 v h) b375 b374 (neg2 b22) b349 b79 b58 (neg2 b29) b243 (neg2 b36) b540 b373 (neg2 b476) (neg2 b26) b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b517 : v 517 := u5x3 (d9979 v h) (neg2 b60) b379 b34 b518
  have b96 : v 96 := u2x1 h.g17.c1499 (neg2 b303)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b27 : ¬ v 27 := u4x1 h.g5.c456 (neg2 b26) (neg2 b42) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  exact u2x2 h.g26.c2275 b377 b61

theorem d13247 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 542 ∨ ¬ v 378 ∨ ¬ v 293 ∨ v 476 ∨ v 475 ∨ v 443 ∨ v 575 ∨ ¬ v 93 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u5x5 (d9176 v h) (neg2 b542) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)

theorem d13248 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 16 ∨ ¬ v 15 ∨ ¬ v 546 ∨ ¬ v 542 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b6 : v 6 := u3x2 h.g31.c2738 (neg2 b546) (neg2 b335)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d13249 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 373 ∨ ¬ v 378 ∨ ¬ v 22 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 33 ∨ ¬ v 29 ∨ v 475 ∨ ¬ v 101 ∨ ¬ v 36 ∨ ¬ v 509 ∨ v 443 ∨ v 575 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b20 : v 20 := u11x0 (d13247 v h) (neg2 b542) (neg2 b378) (neg2 b293) b476 b475 b443 b575 (neg2 b93) b576 b444
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b64 : ¬ v 64 := u3x1 h.g39.c3442 (neg2 b612) b38
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b335 : ¬ v 335 := u5x0 (d13248 v h) (neg2 b16) (neg2 b15) (neg2 b546) (neg2 b542)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b610 : ¬ v 610 := u3x0 h.g38.c3417 (neg2 b353) b30
  have b607 : ¬ v 607 := u3x0 h.g38.c3392 (neg2 b380) b30
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  exact u6x6 (d10264 v h) b28 (neg2 b293) b610 b608 (neg2 b101) b607

theorem d13250 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 22 ∨ v 375 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 33 ∨ ¬ v 29 ∨ v 475 ∨ ¬ v 101 ∨ ¬ v 36 ∨ ¬ v 509 ∨ v 443 ∨ v 575 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b34 : ¬ v 34 := u24x0 (d13249 v h) (neg2 b373) (neg2 b378) (neg2 b22) (neg2 b477) b476 (neg2 b33) (neg2 b29) b475 (neg2 b101) (neg2 b36) (neg2 b509) b443 b575 b7 (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b20 : v 20 := u10x8 (d12786 v h) b576 b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 (neg2 b93)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b1 : v 1 := u5x0 (d11868 v h) b542 b305 (neg2 b84) (neg2 b59)
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d13251 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : v 33 := u5x0 (d13246 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b375 : ¬ v 375 := u9x0 (d13238 v h) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b576 b444
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b378 : ¬ v 378 := u23x0 (d13250 v h) (neg2 b22) b375 (neg2 b477) b476 (neg2 b33) (neg2 b29) b475 (neg2 b101) (neg2 b36) (neg2 b509) b443 b575 b7 (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b26 : ¬ v 26 := u12x1 (d13222 v h) (neg2 b34) (neg2 b22) (neg2 b29) b119 b243 b79 b58 (neg2 b33) (neg2 b102) (neg2 b60) (neg2 b69)
  have b303 : v 303 := u6x4 (d10035 v h) b89 (neg2 b299) b301 b300 b304
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b21 : v 21 := u3x2 h.g17.c1502 (neg2 b303) (neg2 b93)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d13252 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b476 : v 476 := u5x0 (d13251 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : v 33 := u5x0 (d13246 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b34 : v 34 := u7x0 (d13128 v h) b411 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d13253 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b509 : v 509 := u5x0 (d13223 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : ¬ v 208 := u5x0 (d13236 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b33 : v 33 := u5x0 (d13246 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b476 : v 476 := u5x0 (d13251 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b378 : ¬ v 378 := u5x0 (d13252 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b21 : v 21 := u3x2 h.g17.c1502 (neg2 b303) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g17.c1500 (neg2 b303) b9
  have b34 : ¬ v 34 := u12x0 (d13222 v h) (neg2 b26) (neg2 b22) (neg2 b29) b119 b243 b79 b58 (neg2 b33) (neg2 b102) (neg2 b60) (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b25 : v 25 := u6x4 (d9793 v h) b58 (neg2 b74) b119 b117 b118
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b539 : ¬ v 539 := u5x4 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d13254 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 8 ∨ v 475 ∨ v 509 ∨ v 297 ∨ v 248 ∨ v 36 ∨ ¬ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b81 : ¬ v 81 := u3x1 h.g16.c1445 (neg2 b295) b36
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d13255 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 373 ∨ v 8 ∨ v 509 ∨ ¬ v 34 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d13256 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 509 ∨ ¬ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b475 : ¬ v 475 := u6x0 (d13083 v h) b36 (neg2 b69) (neg2 b17) (neg2 b102) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b59 : ¬ v 59 := u15x0 (d13254 v h) b8 b475 b509 b297 b248 b36 (neg2 b34) b476 b33 (neg2 b85) (neg2 b2) (neg2 b102) (neg2 b60) b247
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b341 : ¬ v 341 := u9x0 (d13255 v h) b373 b8 b509 (neg2 b34) b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b414 : v 414 := u6x0 (d12721 v h) b373 (neg2 b82) b413 (neg2 b137) (neg2 b69)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  exact u3x3 h.g35.c3075 (neg2 b578) (neg2 b329) b18

theorem d13257 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 443 ∨ v 575 ∨ v 509 ∨ ¬ v 208 ∨ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 173 ∨ v 576 ∨ v 444 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d13258 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ v 22 ∨ v 1 ∨ v 373 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3079 (neg2 b353) b22
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b13 : ¬ v 13 := u4x1 h.g0.c49 (neg2 b7) (neg2 b20) (neg2 b23)
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  exact u2x2 h.g10.c930 (neg2 b179) (neg2 b98)

theorem d13259 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 1 ∨ v 81 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 477 ∨ v 373 ∨ v 475 ∨ v 17 ∨ ¬ v 27 ∨ v 253 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 7 ∨ ¬ v 93 ∨ v 252 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b305 : ¬ v 305 := u10x1 (d13187 v h) b22 b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b542 : ¬ v 542 := u12x0 (d13258 v h) b22 b1 b373 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b60) b177
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d13260 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 546 ∨ v 543 ∨ v 542 ∨ v 540 ∨ v 539 ∨ v 544 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d13261 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 542 ∨ v 58 ∨ v 540 ∨ ¬ v 22 ∨ ¬ v 8 ∨ ¬ v 508 ∨ ¬ v 341 ∨ v 373 ∨ v 17 ∨ ¬ v 34 ∨ v 257 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c543 (neg2 b34) (neg2 b38) (neg2 b50)
  have b619 : ¬ v 619 := u3x0 h.g39.c3514 (neg2 b378) b52
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3525 (neg2 b64) b54
  have b104 : ¬ v 104 := u5x2 (d10289 v h) b54 (neg2 b305) b620 b619
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b353 : ¬ v 353 := u5x3 (d10098 v h) b97 b354 b355 b358
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b317 : ¬ v 317 := u11x0 (d13260 v h) b546 b543 b542 b540 b539 b544 (neg2 b8) (neg2 b7) (neg2 b85) (neg2 b84)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b24 : v 24 := u9x0 (d12458 v h) (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)
  exact u4x4 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38) (neg2 b40)

theorem d13262 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 540 ∨ v 1 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b5 : v 5 := u7x3 (d12609 v h) (neg2 b323) b444 b1 b17 b540 (neg2 b84)
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d13263 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 375 ∨ v 11 ∨ ¬ v 22 ∨ ¬ v 8 ∨ ¬ v 508 ∨ v 373 ∨ v 17 ∨ ¬ v 27 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b35 : ¬ v 35 := u4x2 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b38)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b6 : v 6 := u12x11 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d13264 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ ¬ v 8 ∨ ¬ v 508 ∨ v 477 ∨ v 373 ∨ v 17 ∨ ¬ v 34 ∨ v 476 ∨ v 257 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b22 : v 22 := u20x0 (d13259 v h) b1 b81 (neg2 b63) (neg2 b8) b477 b373 b475 b17 (neg2 b27) b253 (neg2 b20) b476 (neg2 b7) (neg2 b93) b252 b576 b444 (neg2 b60) (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b323 : ¬ v 323 := u10x0 (d13262 v h) b540 b1 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b30 : ¬ v 30 := u16x0 (d13263 v h) b375 b11 (neg2 b22) (neg2 b8) (neg2 b508) b373 b17 (neg2 b27) (neg2 b7) (neg2 b93) (neg2 b85) b576 b444 (neg2 b102) (neg2 b60)
  have b353 : ¬ v 353 := u5x1 (d10365 v h) b30 b477 b476 b475
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b58 : v 58 := u16x2 (d13261 v h) b375 b542 b540 (neg2 b22) (neg2 b8) (neg2 b508) (neg2 b341) b373 b17 (neg2 b34) b257 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d13265 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 509 ∨ ¬ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b17 : ¬ v 17 := u8x0 (d13256 v h) b509 (neg2 b34) b476 b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b59 : ¬ v 59 := u12x0 (d13257 v h) b443 b575 b509 (neg2 b208) b36 b476 b33 (neg2 b173) b576 b444 (neg2 b102)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b8 : v 8 := u9x2 (d13255 v h) (neg2 b341) b373 b509 (neg2 b34) b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b540 : v 540 := u13x0 (d13264 v h) (neg2 b8) (neg2 b508) b477 b373 b17 (neg2 b34) b476 b257 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20) (neg2 b24)

theorem d13266 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 291 ∨ ¬ v 8 ∨ v 337 ∨ v 289 ∨ v 443 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d13267 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 8 ∨ v 361 ∨ ¬ v 359 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 102 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b364 : v 364 := u6x2 (d10107 v h) b14 (neg2 b85) (neg2 b359) b361 b360
  exact u3x3 h.g22.c1975 (neg2 b364) (neg2 b102) b39

theorem d13268 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d13256 v h) b509 (neg2 b34) b476 b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b59 : ¬ v 59 := u12x0 (d13257 v h) b443 b575 b509 (neg2 b208) b36 b476 b33 (neg2 b173) b576 b444 (neg2 b102)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b477 : v 477 := u9x0 (d13265 v h) b509 (neg2 b34) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b8 : v 8 := u7x0 (d10032 v h) (neg2 b85) b298 b295 (neg2 b293) b297 b294
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b5 : ¬ v 5 := u15x0 (d13266 v h) b291 (neg2 b8) b337 b289 b443 (neg2 b20) (neg2 b34) (neg2 b7) (neg2 b93) (neg2 b85) (neg2 b2) b444 (neg2 b102) (neg2 b60)
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b13 : ¬ v 13 := u10x0 (d13267 v h) (neg2 b8) b361 (neg2 b359) (neg2 b34) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b102) b360
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  exact u6x6 (d10129 v h) b5 (neg2 b287) b542 b540 b539 (neg2 b84)

theorem d13269 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 612 ∨ ¬ v 509 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b475 : ¬ v 475 := u6x0 (d13083 v h) b36 (neg2 b69) (neg2 b17) (neg2 b102) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d13270 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 509 ∨ ¬ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b17 : ¬ v 17 := u8x0 (d13269 v h) b612 (neg2 b509) (neg2 b34) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b343 : ¬ v 343 := u3x0 h.g20.c1817 (neg2 b81) b36
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b53 : ¬ v 53 := u4x3 h.g6.c542 (neg2 b34) (neg2 b37) (neg2 b50)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  exact u5x5 (d10912 v h) b53 (neg2 b90) b564 (neg2 b379) (neg2 b299)

theorem d13271 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 373 ∨ v 477 ∨ v 374 ∨ v 36 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b475 : ¬ v 475 := u6x0 (d13083 v h) b36 (neg2 b69) (neg2 b17) (neg2 b102) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  exact u4x4 (d10301 v h) (neg2 b83) b374 b375 b373

theorem d13272 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 341 ∨ v 373 ∨ v 374 ∨ v 345 ∨ v 346 ∨ ¬ v 137 ∨ v 342 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  exact u4x4 (d10301 v h) (neg2 b83) b374 b375 b373

theorem d13273 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ v 81 ∨ v 614 ∨ ¬ v 509 ∨ v 248 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 57 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d13274 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 301 ∨ ¬ v 8 ∨ ¬ v 299 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 102 ∨ v 300 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  exact u7x7 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b303 b304

theorem d13275 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 8 ∨ ¬ v 341 ∨ v 373 ∨ v 374 ∨ ¬ v 509 ∨ v 273 ∨ v 248 ∨ v 345 ∨ ¬ v 20 ∨ ¬ v 34 ∨ v 272 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b612 : v 612 := u10x0 (d13273 v h) b81 b614 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b9 : ¬ v 9 := u12x0 (d13274 v h) b301 (neg2 b8) (neg2 b299) (neg2 b20) (neg2 b34) (neg2 b7) (neg2 b93) (neg2 b85) (neg2 b2) (neg2 b102) b300
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c542 (neg2 b34) (neg2 b37) (neg2 b50)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d13276 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b509 : v 509 := u8x0 (d13268 v h) (neg2 b34) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b373 : ¬ v 373 := u8x0 (d13270 v h) (neg2 b509) (neg2 b34) b476 b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u9x0 (d13271 v h) b373 b477 b374 b36 b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u9x0 (d13272 v h) (neg2 b341) b373 b374 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b375 : v 375 := u19x0 (d13275 v h) (neg2 b8) (neg2 b341) b373 b374 (neg2 b509) b273 b248 b345 (neg2 b20) (neg2 b34) b272 (neg2 b7) (neg2 b93) (neg2 b2) (neg2 b137) (neg2 b102) (neg2 b60) b247
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b325 : v 325 := u7x6 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b543 : v 543 := u9x6 (d8351 v h) (neg2 b329) b544 b6 b444 b443 b4 (neg2 b85) b18
  exact u2x2 h.g31.c2710 (neg2 b543) (neg2 b83)

theorem d13277 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 475 ∨ ¬ v 27 ∨ ¬ v 208 ∨ v 477 ∨ v 411 ∨ ¬ v 373 ∨ v 414 ∨ v 509 ∨ ¬ v 36 ∨ v 413 ∨ v 34 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b17 : ¬ v 17 := u15x9 (d13007 v h) (neg2 b36) (neg2 b38) b544 b414 b413 b508 b62 (neg2 b20) b509 b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  exact u10x10 (d13187 v h) b22 (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444

theorem d13278 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 208 ∨ v 477 ∨ ¬ v 373 ∨ v 58 ∨ v 509 ∨ ¬ v 36 ∨ v 34 ∨ v 476 ∨ v 507 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b8 : v 8 := u21x0 (d13277 v h) b475 (neg2 b27) (neg2 b208) b477 b411 (neg2 b373) b414 b509 (neg2 b36) b413 b34 b476 (neg2 b378) (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) b18 b159 (neg2 b60)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b79 : v 79 := u11x0 (d12697 v h) (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b599 : ¬ v 599 := u2x0 h.g37.c3300 (neg2 b79)
  have b243 : v 243 := u20x3 (d13169 v h) (neg2 b30) b78 (neg2 b29) b600 b596 b540 b507 b599 (neg2 b36) b508 (neg2 b208) b58 b595 b539 b509 b17 b18 (neg2 b60) (neg2 b69)
  exact u3x3 h.g13.c1184 (neg2 b243) (neg2 b93) b21

theorem d13279 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 477 ∨ ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b475 : v 475 := u14x0 (d13278 v h) (neg2 b208) b477 (neg2 b373) b58 b509 (neg2 b36) b34 b476 b507 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b29 : v 29 := u3x2 h.g27.c2421 (neg2 b475) (neg2 b379)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13280 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 17 ∨ v 614 ∨ ¬ v 341 ∨ v 208 ∨ v 411 ∨ v 414 ∨ ¬ v 36 ∨ v 413 ∨ v 612 ∨ ¬ v 378 ∨ v 148 ∨ v 207 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 444 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 73 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b20 : ¬ v 20 := u4x0 h.g4.c356 (neg2 b22) (neg2 b36) (neg2 b38)
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  exact u5x5 (d10346 v h) (neg2 b341) b20 b445 b443 b444

theorem d13281 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 614 ∨ ¬ v 341 ∨ v 475 ∨ v 612 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d13282 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ v 614 ∨ ¬ v 341 ∨ v 208 ∨ v 411 ∨ v 414 ∨ ¬ v 36 ∨ v 413 ∨ v 612 ∨ ¬ v 378 ∨ v 148 ∨ v 207 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 444 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 73 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b8 : v 8 := u20x0 (d13280 v h) (neg2 b17) b614 (neg2 b341) b208 b411 b414 (neg2 b36) b413 b612 (neg2 b378) b148 b207 (neg2 b3) (neg2 b85) b444 b18 (neg2 b102) (neg2 b73) b206
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d13283 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 539 ∨ ¬ v 20 ∨ v 614 ∨ ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 612 ∨ v 508 ∨ v 507 ∨ ¬ v 7 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b305 : ¬ v 305 := u5x1 (d10272 v h) b38 b614 b612 (neg2 b102)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  exact u5x5 (d10127 v h) b305 b542 b540 b539 (neg2 b84)

theorem d13284 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u11x0 (d13279 v h) b477 (neg2 b373) b509 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b20 : v 20 := u11x0 (d13281 v h) b614 (neg2 b341) b475 b612 b476 (neg2 b378) (neg2 b93) b576 b444 (neg2 b102)
  have b17 : ¬ v 17 := u20x0 (d13282 v h) (neg2 b20) b614 (neg2 b341) b208 b411 b414 (neg2 b36) b413 b612 (neg2 b378) b148 b207 (neg2 b3) (neg2 b85) b444 b18 (neg2 b102) (neg2 b73) b206
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b539 : ¬ v 539 := u3x0 h.g31.c2676 (neg2 b382) b15
  have b22 : ¬ v 22 := u13x0 (d13283 v h) b539 (neg2 b20) b614 (neg2 b373) b509 (neg2 b36) b612 b508 b507 (neg2 b7) (neg2 b102) (neg2 b84)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b8 : v 8 := u5x1 (d10320 v h) (neg2 b99) b208 b207 b206
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d13285 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 208 ∨ ¬ v 20 ∨ v 411 ∨ ¬ v 373 ∨ v 414 ∨ v 509 ∨ ¬ v 36 ∨ v 413 ∨ v 34 ∨ ¬ v 7 ∨ v 148 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b544 : v 544 := u15x2 (d13007 v h) (neg2 b36) (neg2 b38) b414 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d13286 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 20 ∨ ¬ v 477 ∨ v 411 ∨ ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 413 ∨ v 34 ∨ v 476 ∨ v 507 ∨ ¬ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u17x0 (d13285 v h) (neg2 b208) (neg2 b20) b411 (neg2 b373) b414 b509 (neg2 b36) b413 b34 (neg2 b7) b148 (neg2 b3) (neg2 b85) b18 b159 (neg2 b60)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b35 : v 35 := u13x0 (d13137 v h) b23 (neg2 b20) b612 b508 (neg2 b36) b507 b509 b17 (neg2 b93) b576 b444 (neg2 b102)
  have b65 : ¬ v 65 := u3x1 h.g23.c2054 (neg2 b373) b13
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b29 : v 29 := u7x6 (d5674 v h) b507 b580 b31 b63 b476 (neg2 b94)
  exact u4x4 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29) (neg2 b32)

theorem d13287 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 29 ∨ v 208 ∨ ¬ v 20 ∨ ¬ v 373 ∨ v 414 ∨ v 509 ∨ ¬ v 36 ∨ v 413 ∨ v 612 ∨ v 508 ∨ v 507 ∨ ¬ v 7 ∨ v 207 ∨ ¬ v 173 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b614 : v 614 := u13x3 (d13283 v h) (neg2 b22) b539 (neg2 b20) (neg2 b373) b509 (neg2 b36) b612 b508 b507 (neg2 b7) (neg2 b102) (neg2 b84)
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b544 : v 544 := u11x4 (d12649 v h) (neg2 b173) b62 (neg2 b614) b8 b509 (neg2 b29) b207 (neg2 b85) b208 b206
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d13288 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 208 ∨ ¬ v 20 ∨ ¬ v 293 ∨ ¬ v 373 ∨ v 78 ∨ v 509 ∨ ¬ v 36 ∨ v 508 ∨ v 507 ∨ ¬ v 378 ∨ ¬ v 7 ∨ v 148 ∨ v 207 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 73 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u6x6 (d10136 v h) b8 (neg2 b293) b546 b544 b543 (neg2 b85)

theorem d13289 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 509 ∨ ¬ v 36 ∨ v 508 ∨ v 257 ∨ v 507 ∨ ¬ v 7 ∨ v 258 ∨ v 192 ∨ v 182 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b79 : ¬ v 79 := u6x0 (d9889 v h) (neg2 b73) b259 b21 b257 b258
  exact u11x11 (d12697 v h) b79 (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177

theorem d13290 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b477 : v 477 := u10x0 (d13284 v h) (neg2 b373) b509 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u18x0 (d13286 v h) (neg2 b20) (neg2 b477) b411 (neg2 b373) b509 (neg2 b36) b413 b34 b476 b507 (neg2 b7) (neg2 b173) (neg2 b3) (neg2 b85) b18 (neg2 b102) (neg2 b60)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b17 : ¬ v 17 := u19x0 (d13287 v h) (neg2 b29) b208 (neg2 b20) (neg2 b373) b414 b509 (neg2 b36) b413 b612 b508 b507 (neg2 b7) b207 (neg2 b173) b18 (neg2 b102) (neg2 b73) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b8 : v 8 := u18x0 (d13288 v h) b208 (neg2 b20) (neg2 b293) (neg2 b373) b78 b509 (neg2 b36) b508 b507 (neg2 b378) (neg2 b7) b148 b207 (neg2 b85) b18 (neg2 b73) b206
  have b614 : ¬ v 614 := u15x0 (d13289 v h) (neg2 b8) (neg2 b20) b509 (neg2 b36) b508 b257 b507 (neg2 b7) b258 b192 b182 b194 (neg2 b60) b177
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b28 : ¬ v 28 := u4x2 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u6x6 (d10264 v h) b28 (neg2 b293) b610 b608 (neg2 b101) b607

theorem d13291 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b477 : v 477 := u10x0 (d13284 v h) (neg2 b373) b509 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : ¬ v 20 := u10x0 (d13290 v h) (neg2 b373) b509 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b19 : v 19 := u8x7 (d5958 v h) (neg2 b293) b576 b20 (neg2 b93) b444 b443 b575
  exact u11x11 (d12705 v h) (neg2 b293) (neg2 b19) b508 b576 b444 b507 b443 b575 b509 b20 (neg2 b93)

theorem d13292 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 208 ∨ ¬ v 20 ∨ ¬ v 341 ∨ v 373 ∨ v 78 ∨ v 374 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b346 : v 346 := u9x5 (d13272 v h) b8 (neg2 b341) b373 b374 b345 (neg2 b137) b342 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d13293 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 317 ∨ v 79 ∨ v 509 ∨ ¬ v 36 ∨ v 508 ∨ v 507 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 192 ∨ v 182 ∨ v 576 ∨ v 444 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  exact u11x11 (d12697 v h) b79 (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177

theorem d13294 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 477 ∨ v 79 ∨ v 373 ∨ v 509 ∨ ¬ v 36 ∨ v 34 ∨ v 476 ∨ v 507 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b20 : v 20 := u11x0 (d13281 v h) b614 (neg2 b341) b475 b612 b476 (neg2 b378) (neg2 b93) b576 b444 (neg2 b102)
  have b8 : ¬ v 8 := u18x0 (d13293 v h) (neg2 b20) (neg2 b317) b79 b509 (neg2 b36) b508 b507 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 b194 (neg2 b60) b177
  have b208 : ¬ v 208 := u12x1 (d13292 v h) b8 (neg2 b20) (neg2 b341) b373 b78 b374 (neg2 b36) b34 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b345 : v 345 := u9x4 (d13272 v h) b8 (neg2 b341) b373 b374 b346 (neg2 b137) b342 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13295 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 373 ∨ v 374 ∨ v 375 ∨ v 414 ∨ v 413 ∨ v 88 ∨ ¬ v 7 ∨ v 207 ∨ ¬ v 173 ∨ ¬ v 3 ∨ v 18 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d13296 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 297 ∨ ¬ v 208 ∨ ¬ v 20 ∨ ¬ v 293 ∨ v 295 ∨ v 78 ∨ ¬ v 36 ∨ v 34 ∨ v 148 ∨ ¬ v 85 ∨ v 18 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b298 : v 298 := u7x2 (d10032 v h) b8 (neg2 b85) b295 (neg2 b293) b297 b294
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b99 : ¬ v 99 := u3x1 h.g16.c1463 (neg2 b298) b8
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d13297 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 20 ∨ v 79 ∨ v 509 ∨ ¬ v 36 ∨ v 34 ∨ v 257 ∨ v 507 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 192 ∨ v 182 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b614 : ¬ v 614 := u15x0 (d13289 v h) (neg2 b8) (neg2 b20) b509 (neg2 b36) b508 b257 b507 (neg2 b7) b258 b192 b182 b194 (neg2 b60) b177
  have b317 : ¬ v 317 := u18x2 (d13293 v h) (neg2 b8) (neg2 b20) b79 b509 (neg2 b36) b508 b507 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 b194 (neg2 b60) b177
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d13298 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 293 ∨ v 295 ∨ v 78 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 18 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b297 : v 297 := u14x1 (d13296 v h) b8 (neg2 b208) (neg2 b20) (neg2 b293) b295 b78 (neg2 b36) b34 b148 (neg2 b85) b18 b159 (neg2 b60)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u4x4 (d12486 v h) (neg2 b297) (neg2 b27) (neg2 b173) (neg2 b208)

theorem d13299 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b373 : ¬ v 373 := u9x0 (d13291 v h) b509 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b475 : ¬ v 475 := u14x0 (d13295 v h) b373 b374 b375 b414 b413 b88 (neg2 b7) b207 (neg2 b173) (neg2 b3) b18 (neg2 b60) b206
  have b477 : v 477 := u13x1 (d13294 v h) b475 b79 b373 b509 (neg2 b36) b34 b476 b507 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u11x9 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 (neg2 b93)
  have b8 : ¬ v 8 := u18x0 (d13297 v h) (neg2 b20) b79 b509 (neg2 b36) b34 b257 b507 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  have b208 : ¬ v 208 := u13x0 (d13298 v h) b8 (neg2 b20) (neg2 b293) b295 b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 b159 (neg2 b60)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13300 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 27 ∨ ¬ v 208 ∨ v 475 ∨ ¬ v 373 ∨ v 477 ∨ ¬ v 509 ∨ ¬ v 36 ∨ v 413 ∨ v 34 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b443 : ¬ v 443 := u3x0 h.g26.c2296 (neg2 b380) b22
  have b575 : ¬ v 575 := u3x0 h.g35.c3054 (neg2 b380) b22
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b17 : v 17 := u10x6 (d13187 v h) b22 (neg2 b305) b477 (neg2 b27) b475 b476 (neg2 b93) b576 b444
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b614 : ¬ v 614 := u10x4 (d12280 v h) b21 b576 b444 (neg2 b299) b443 b575 (neg2 b36) (neg2 b20) (neg2 b93)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d13301 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 59 ∨ ¬ v 299 ∨ ¬ v 36 ∨ v 34 ∨ v 583 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b21 : v 21 := u8x3 (d12304 v h) (neg2 b59) (neg2 b299) (neg2 b614) b17 (neg2 b36) (neg2 b20) (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b114 : ¬ v 114 := u11x0 (d12281 v h) b9 (neg2 b299) b37 (neg2 b365) b583 b584 (neg2 b36) (neg2 b20) b242 b241
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b359 : ¬ v 359 := u5x0 (d9192 v h) (neg2 b614) (neg2 b36) (neg2 b7) (neg2 b542)
  have b92 : v 92 := u12x3 (d12371 v h) b413 b114 b414 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  exact u6x6 (d10195 v h) b10 (neg2 b299) b574 b572 b571 (neg2 b92)

theorem d13302 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 373 ∨ v 477 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b509 : v 509 := u8x0 (d13299 v h) (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b8 : v 8 := u19x0 (d13300 v h) (neg2 b27) (neg2 b208) b475 (neg2 b373) b477 (neg2 b509) (neg2 b36) b413 b34 b476 (neg2 b378) (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) b18 (neg2 b102) (neg2 b60)
  have b614 : ¬ v 614 := u11x0 (d13301 v h) (neg2 b8) (neg2 b20) (neg2 b59) (neg2 b299) (neg2 b36) b34 b583 (neg2 b102) (neg2 b60) (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b79 : ¬ v 79 := u6x0 (d9889 v h) (neg2 b73) b259 b21 b257 b258
  exact u11x11 (d12697 v h) b79 (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177

theorem d13303 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 477 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b475 : v 475 := u10x0 (d13302 v h) (neg2 b373) b477 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b380 : ¬ v 380 := u3x1 h.g26.c2296 (neg2 b443) b22
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  exact u2x2 h.g30.c2653 b380 b64

theorem d13304 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 341 ∨ ¬ v 208 ∨ v 373 ∨ v 374 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : v 78 := u12x5 (d13292 v h) b8 (neg2 b208) (neg2 b20) (neg2 b341) b373 b374 (neg2 b36) b34 (neg2 b102) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  exact u3x3 (d8262 v h) (neg2 b78) b414 b413

theorem d13305 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 301 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 299 ∨ ¬ v 36 ∨ v 34 ∨ v 583 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b21 : v 21 := u10x0 (d12280 v h) b576 b444 (neg2 b299) (neg2 b614) b443 b575 (neg2 b36) (neg2 b20) (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b114 : ¬ v 114 := u11x0 (d12281 v h) b9 (neg2 b299) b37 (neg2 b365) b583 b584 (neg2 b36) (neg2 b20) b242 b241
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b92 : v 92 := u12x3 (d12371 v h) b413 b114 b414 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  exact u3x3 h.g17.c1501 (neg2 b303) (neg2 b92) b10

theorem d13306 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 373 ∨ v 477 ∨ ¬ v 509 ∨ ¬ v 36 ∨ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u10x0 (d13304 v h) (neg2 b341) (neg2 b208) b373 b374 (neg2 b36) b34 (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b614 : ¬ v 614 := u11x0 (d13305 v h) b301 (neg2 b8) (neg2 b20) (neg2 b299) (neg2 b36) b34 b583 (neg2 b102) (neg2 b60) (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d13307 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 299 ∨ ¬ v 36 ∨ v 34 ∨ v 88 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b304 : ¬ v 304 := u3x0 h.g17.c1508 (neg2 b99) b10
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  exact u9x9 (d12716 v h) (neg2 b475) (neg2 b17) b304 (neg2 b299) (neg2 b29) (neg2 b3) (neg2 b85) (neg2 b93) b300

theorem d13308 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u8x0 (d13299 v h) (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b475 : ¬ v 475 := u8x0 (d13307 v h) (neg2 b299) (neg2 b36) b34 b88 (neg2 b102) (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u9x0 (d13303 v h) b477 (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  exact u11x11 (d13306 v h) b475 b373 b477 (neg2 b509) (neg2 b36) b34 b476 b33 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13309 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 8 ∨ ¬ v 373 ∨ v 78 ∨ ¬ v 20 ∨ ¬ v 614 ∨ ¬ v 477 ∨ ¬ v 299 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b295 : v 295 := u13x4 (d13298 v h) (neg2 b208) b8 (neg2 b20) (neg2 b293) b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 b159 (neg2 b60)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b539 : ¬ v 539 := u2x0 h.g30.c2668 (neg2 b82)
  have b547 : ¬ v 547 := u2x0 h.g31.c2750 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b21 : v 21 := u10x0 (d12280 v h) b576 b444 (neg2 b299) (neg2 b614) b443 b575 (neg2 b36) (neg2 b20) (neg2 b93)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  exact u6x6 (d10133 v h) b9 (neg2 b299) b542 b540 b539 (neg2 b84)

theorem d13310 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 20 ∨ ¬ v 614 ∨ ¬ v 477 ∨ ¬ v 299 ∨ ¬ v 36 ∨ v 34 ∨ v 583 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b8 : ¬ v 8 := u11x1 (d13301 v h) (neg2 b614) (neg2 b20) (neg2 b59) (neg2 b299) (neg2 b36) b34 b583 (neg2 b102) (neg2 b60) (neg2 b69)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b208 : ¬ v 208 := u17x0 (d13309 v h) b8 (neg2 b373) b78 (neg2 b20) (neg2 b614) (neg2 b477) (neg2 b299) (neg2 b36) b34 (neg2 b7) (neg2 b173) (neg2 b85) b18 b159 (neg2 b60) (neg2 b84)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u6x6 (d10136 v h) b8 (neg2 b293) b546 b544 b543 (neg2 b85)

theorem d13311 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u8x0 (d13299 v h) (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b475 : ¬ v 475 := u8x0 (d13307 v h) (neg2 b299) (neg2 b36) b34 b88 (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u8x0 (d13308 v h) (neg2 b36) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b20 : v 20 := u10x8 (d12786 v h) b576 b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b373 : ¬ v 373 := u12x0 (d13310 v h) (neg2 b20) (neg2 b614) (neg2 b477) (neg2 b299) (neg2 b36) b34 b583 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b8 : ¬ v 8 := u11x2 (d13305 v h) (neg2 b614) b301 (neg2 b20) (neg2 b299) (neg2 b36) b34 b583 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u13x0 (d13298 v h) b8 (neg2 b20) (neg2 b293) b295 b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 b159 (neg2 b60)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13312 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 36 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b17 : ¬ v 17 := u6x3 (d13083 v h) (neg2 b475) b36 (neg2 b69) (neg2 b102) (neg2 b60)
  exact u2x2 (d8425 v h) b17 (neg2 b443)

theorem d13313 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 335 ∨ ¬ v 38 ∨ v 579 ∨ ¬ v 37 ∨ ¬ v 299 ∨ v 477 ∨ v 475 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 476 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b29 : ¬ v 29 := u4x0 h.g5.c443 (neg2 b30) (neg2 b37) (neg2 b38)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u6x6 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94) b580

theorem d13314 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 373 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 317 ∨ ¬ v 299 ∨ v 477 ∨ v 475 ∨ ¬ v 27 ∨ v 345 ∨ ¬ v 208 ∨ v 346 ∨ v 433 ∨ v 413 ∨ v 34 ∨ v 476 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b445 : ¬ v 445 := u5x0 (d8210 v h) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b443 : ¬ v 443 := u2x0 h.g26.c2291 (neg2 b83)
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b542 : ¬ v 542 := u14x0 (d13313 v h) (neg2 b335) (neg2 b38) b579 (neg2 b37) (neg2 b299) b477 b475 (neg2 b27) (neg2 b94) b476 (neg2 b7) (neg2 b2) (neg2 b60)
  have b540 : v 540 := u8x0 (d12541 v h) b542 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b12 : v 12 := u5x2 (d9917 v h) (neg2 b64) (neg2 b380) b434 b433
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d13315 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 317 ∨ ¬ v 299 ∨ v 477 ∨ v 475 ∨ ¬ v 27 ∨ v 345 ∨ ¬ v 208 ∨ v 346 ∨ v 433 ∨ v 413 ∨ v 34 ∨ v 476 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 18 ∨ v 159 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b445 : ¬ v 445 := u5x0 (d8210 v h) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b8 : v 8 := u24x0 (d13314 v h) (neg2 b373) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299) b477 b475 (neg2 b27) b345 (neg2 b208) b346 b433 b413 b34 b476 (neg2 b7) (neg2 b3) (neg2 b85) (neg2 b2) b18 b159 (neg2 b60) (neg2 b84)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b542 : v 542 := u8x1 (d12541 v h) b540 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d13316 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 81 ∨ v 58 ∨ v 410 ∨ v 1 ∨ v 17 ∨ v 373 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 317 ∨ ¬ v 20 ∨ v 257 ∨ ¬ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b24 : v 24 := u9x0 (d12458 v h) (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b22 : ¬ v 22 := u4x0 h.g4.c363 (neg2 b24) (neg2 b38) (neg2 b40)
  have b542 : v 542 := u7x4 (d11549 v h) (neg2 b317) b410 b15 b1 (neg2 b84) b539
  exact u12x12 (d13258 v h) (neg2 b542) b22 b1 b373 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b60) b177

theorem d13317 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 36 ∨ v 34 ∨ v 476 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b445 : ¬ v 445 := u5x0 (d8210 v h) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)
  have b373 : ¬ v 373 := u24x0 (d13315 v h) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299) b477 b475 (neg2 b27) b345 (neg2 b208) b346 b433 b413 b34 b476 (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b18 b159 (neg2 b60) (neg2 b84)
  have b17 : ¬ v 17 := u9x0 (d13271 v h) b373 b477 b374 b36 b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : v 8 := u9x0 (d13272 v h) (neg2 b341) b373 b374 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b38 : ¬ v 38 := u18x0 (d13316 v h) b81 b58 b410 b1 b17 b373 (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b20) b257 (neg2 b7) (neg2 b93) b576 b444 (neg2 b60) (neg2 b84)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d13318 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 411 ∨ ¬ v 373 ∨ v 414 ∨ v 413 ∨ ¬ v 2 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d13319 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 544 ∨ v 546 ∨ ¬ v 293 ∨ ¬ v 378 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  exact u6x6 (d10136 v h) b8 (neg2 b293) b546 b544 b543 (neg2 b85)

theorem d13320 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u7x0 (d13311 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u8x0 (d13317 v h) b36 b34 b476 b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b8 : v 8 := u6x0 (d13319 v h) b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  exact u12x12 (d13257 v h) (neg2 b59) b443 b575 b509 (neg2 b208) b36 b476 b33 (neg2 b173) b576 b444 (neg2 b102)

theorem d13321 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : ¬ v 34 := u7x0 (d13276 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b36 : ¬ v 36 := u7x0 (d13311 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b477 : v 477 := u8x0 (d13317 v h) b36 b34 b476 b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b373 : ¬ v 373 := u7x0 (d13320 v h) b476 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b8 : v 8 := u7x0 (d10032 v h) (neg2 b85) b298 b295 (neg2 b293) b297 b294
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b21 : ¬ v 21 := u4x0 h.g4.c361 (neg2 b24) (neg2 b37) (neg2 b40)
  exact u3x3 h.g35.c3078 (neg2 b578) (neg2 b347) b21

theorem d13322 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 36 ∨ v 509 ∨ ¬ v 476 ∨ v 257 ∨ v 507 ∨ ¬ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ v 192 ∨ v 182 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b79 : v 79 := u18x2 (d13297 v h) (neg2 b8) (neg2 b20) b509 (neg2 b36) b34 b257 b507 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  exact u2x2 h.g26.c2287 (neg2 b443) (neg2 b79)

theorem d13323 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 9 ∨ ¬ v 29 ∨ v 544 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 36 ∨ v 509 ∨ ¬ v 476 ∨ v 257 ∨ v 33 ∨ ¬ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ v 192 ∨ v 182 ∨ ¬ v 85 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b299 : ¬ v 299 := u6x2 (d11689 v h) b9 (neg2 b347) b540 b539 (neg2 b84)
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b317 : ¬ v 317 := u11x0 (d13260 v h) b546 b543 b542 b540 b539 b544 (neg2 b8) (neg2 b7) (neg2 b85) (neg2 b84)
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b20 : ¬ v 20 := u15x2 (d13289 v h) (neg2 b614) (neg2 b8) b509 (neg2 b36) b508 b257 b507 (neg2 b7) b258 b192 b182 b194 (neg2 b60) b177
  have b50 : ¬ v 50 := u4x3 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b376 : ¬ v 376 := u5x1 (d9977 v h) (neg2 b60) b34 b517 b518
  have b79 : v 79 := u11x0 (d12697 v h) (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  exact u2x2 h.g24.c2152 b376 (neg2 b79)

theorem d13324 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 509 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u6x0 (d13321 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b208 : ¬ v 208 := u18x0 (d13322 v h) (neg2 b8) b34 (neg2 b36) b509 (neg2 b476) b257 b507 (neg2 b7) (neg2 b173) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b373 : ¬ v 373 := u20x0 (d13323 v h) b9 (neg2 b29) b544 (neg2 b8) b34 (neg2 b36) b509 (neg2 b476) b257 b33 (neg2 b7) (neg2 b173) (neg2 b3) b192 b182 (neg2 b85) (neg2 b102) (neg2 b60) (neg2 b84)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b20 : ¬ v 20 := u18x1 (d13297 v h) (neg2 b8) b79 b509 (neg2 b36) b34 b257 b507 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  exact u11x11 (d12697 v h) b79 (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177

theorem d13325 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u6x0 (d13321 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d13324 v h) b509 b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b34 : v 34 := u7x0 (d13128 v h) b411 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  exact u5x5 (d10422 v h) (neg2 b62) b8 b414 b413 b411

theorem d13326 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 34 ∨ ¬ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  exact u7x7 (d13128 v h) b34 b411 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13327 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 34 ∨ ¬ v 62 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  exact u7x7 (d13128 v h) b34 b411 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13329 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 78 ∨ ¬ v 8 ∨ v 304 ∨ v 34 ∨ ¬ v 299 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u6x0 (d13326 v h) b34 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b347 : ¬ v 347 := u6x1 (d11689 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41)
  have b103 : ¬ v 103 := u5x1 (d10314 v h) b44 b208 b207 b206
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b376 : ¬ v 376 := u5x1 (d9976 v h) b63 b34 b517 b518
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b95 : v 95 := u9x3 (d6796 v h) b81 b247 b252 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b37 : v 37 := u7x0 (d11739 v h) (neg2 b95) (neg2 b102) b301 (neg2 b299) b89 b300
  have b21 : v 21 := u3x2 h.g17.c1502 (neg2 b303) (neg2 b93)
  have b586 : v 586 := u5x1 (d10215 v h) b311 (neg2 b95) b584 b583
  have b38 : ¬ v 38 := u4x3 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b37)
  exact u3x3 h.g36.c3161 (neg2 b586) (neg2 b353) b38

theorem d13330 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b509 : v 509 := u6x0 (d13325 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b476 : v 476 := u6x0 (d13321 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b208 : ¬ v 208 := u6x0 (d13326 v h) b34 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b8 : v 8 := u7x0 (d13327 v h) b34 (neg2 b62) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b373 : ¬ v 373 := u11x0 (d13329 v h) b78 (neg2 b8) b304 b34 (neg2 b299) (neg2 b476) b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b96 : v 96 := u2x1 h.g17.c1499 (neg2 b303)
  have b347 : ¬ v 347 := u6x1 (d11689 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b517 : v 517 := u5x3 (d9979 v h) (neg2 b60) b379 b34 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b27 : ¬ v 27 := u4x1 h.g5.c456 (neg2 b26) (neg2 b42) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  exact u2x2 h.g26.c2275 b377 b61

theorem d13331 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b476 : v 476 := u6x0 (d13321 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b509 : v 509 := u6x0 (d13325 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : ¬ v 36 := u6x0 (d13330 v h) b33 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b34 : v 34 := u6x1 (d13326 v h) (neg2 b208) (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d13332 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 373 ∨ v 475 ∨ ¬ v 208 ∨ v 509 ∨ v 413 ∨ v 476 ∨ v 8 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b477 : v 477 := u21x4 (d13277 v h) b8 b475 (neg2 b27) (neg2 b208) b411 (neg2 b373) b414 b509 (neg2 b36) b413 b34 b476 (neg2 b378) (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) b18 b159 (neg2 b60)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b507 : v 507 := u18x10 (d13286 v h) (neg2 b208) (neg2 b20) (neg2 b477) b411 (neg2 b373) b509 (neg2 b36) b413 b34 b476 (neg2 b7) (neg2 b173) (neg2 b3) (neg2 b85) b18 (neg2 b102) (neg2 b60)
  have b295 : v 295 := u13x4 (d13298 v h) (neg2 b208) b8 (neg2 b20) (neg2 b293) b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 b159 (neg2 b60)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  exact u2x2 h.g16.c1439 (neg2 b295) b82

theorem d13333 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 475 ∨ v 443 ∨ v 575 ∨ ¬ v 27 ∨ v 476 ∨ v 8 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u7x7 (d13191 v h) b578 (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576

theorem d13334 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b62 : ¬ v 62 := u7x2 (d13327 v h) b8 b34 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b373 : ¬ v 373 := u18x1 (d13332 v h) b414 b475 (neg2 b208) b509 b413 b476 b8 b34 (neg2 b36) (neg2 b378) (neg2 b7) (neg2 b173) (neg2 b3) (neg2 b85) b18 (neg2 b102) (neg2 b60)
  have b341 : ¬ v 341 := u10x1 (d13304 v h) b8 (neg2 b208) b373 b374 (neg2 b36) b34 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u13x13 (d13298 v h) (neg2 b208) b8 (neg2 b20) (neg2 b293) b295 b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 b159 (neg2 b60)

theorem d13335 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u7x0 (d13334 v h) b509 (neg2 b36) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b62 : ¬ v 62 := u7x2 (d13327 v h) b8 b34 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b614 : ¬ v 614 := u11x2 (d12649 v h) (neg2 b173) b62 b8 b544 b509 (neg2 b29) b207 (neg2 b85) b208 b206
  have b20 : ¬ v 20 := u13x2 (d13283 v h) (neg2 b22) b539 b614 (neg2 b373) b509 (neg2 b36) b612 b508 b507 (neg2 b7) (neg2 b102) (neg2 b84)
  have b293 : ¬ v 293 := u11x2 (d12765 v h) b576 b444 b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b341 : ¬ v 341 := u11x2 (d13281 v h) b20 b614 b475 b612 b476 (neg2 b378) (neg2 b93) b576 b444 (neg2 b102)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13336 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b62 : ¬ v 62 := u7x2 (d13327 v h) b8 b34 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u7x0 (d13334 v h) b509 (neg2 b36) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b373 : ¬ v 373 := u7x0 (d13335 v h) b509 (neg2 b36) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b477 : v 477 := u13x1 (d13294 v h) b475 b79 b373 b509 (neg2 b36) b34 b476 b507 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u11x9 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 (neg2 b93)
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d13337 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b509 : v 509 := u6x0 (d13336 v h) (neg2 b36) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b475 : ¬ v 475 := u8x0 (d13307 v h) (neg2 b299) (neg2 b36) b34 b88 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b62 : ¬ v 62 := u7x2 (d13327 v h) b8 b34 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b114 : v 114 := u12x1 (d12371 v h) b413 b414 b92 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b373 : v 373 := u5x4 (d10303 v h) b11 (neg2 b380) b374 b375
  have b477 : v 477 := u19x5 (d13300 v h) b8 (neg2 b27) (neg2 b208) b475 (neg2 b373) (neg2 b509) (neg2 b36) b413 b34 b476 (neg2 b378) (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) b18 (neg2 b102) (neg2 b60)
  exact u17x17 (d13309 v h) (neg2 b208) b8 (neg2 b373) b78 (neg2 b20) (neg2 b614) (neg2 b477) (neg2 b299) (neg2 b36) b34 (neg2 b7) (neg2 b173) (neg2 b85) b18 b159 (neg2 b60) (neg2 b84)

theorem d13338 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b62 : ¬ v 62 := u7x2 (d13327 v h) b8 b34 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b509 : v 509 := u6x0 (d13336 v h) (neg2 b36) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b475 : ¬ v 475 := u8x0 (d13307 v h) (neg2 b299) (neg2 b36) b34 b88 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u6x0 (d13337 v h) (neg2 b36) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b20 : v 20 := u10x8 (d12786 v h) b576 b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 (neg2 b93)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b373 : v 373 := u5x4 (d10302 v h) b13 (neg2 b381) b374 b375
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  exact u5x5 (d11868 v h) b1 b542 b305 (neg2 b84) (neg2 b59)

theorem d13339 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 414 ∨ v 413 ∨ ¬ v 373 ∨ ¬ v 34 ∨ v 509 ∨ v 543 ∨ v 599 ∨ v 411 ∨ v 8 ∨ v 476 ∨ v 345 ∨ ¬ v 20 ∨ ¬ v 94 ∨ v 475 ∨ v 555 ∨ v 507 ∨ v 36 ∨ ¬ v 33 ∨ ¬ v 7 ∨ v 258 ∨ v 148 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b558 : ¬ v 558 := u3x0 h.g33.c2862 (neg2 b341) b36
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b99 : ¬ v 99 := u6x4 (d10248 v h) b12 (neg2 b305) b602 b600 b599
  have b88 : ¬ v 88 := u6x5 (d10162 v h) b40 (neg2 b317) b558 b556 b555
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b26 : ¬ v 26 := u4x0 h.g5.c431 (neg2 b30) (neg2 b34) (neg2 b38)
  have b32 : ¬ v 32 := u4x3 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  exact u6x6 (d10210 v h) b32 (neg2 b317) b582 b579 (neg2 b94) b580

theorem d13340 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 373 ∨ v 544 ∨ ¬ v 34 ∨ v 509 ∨ v 8 ∨ ¬ v 208 ∨ v 36 ∨ ¬ v 33 ∨ ¬ v 378 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b508 : v 508 := u5x3 (d10125 v h) b39 (neg2 b359) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u4x4 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34) (neg2 b37)

theorem d13341 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 34 ∨ v 509 ∨ v 8 ∨ v 476 ∨ v 475 ∨ ¬ v 208 ∨ v 36 ∨ ¬ v 33 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b555 : ¬ v 555 := u3x0 h.g32.c2837 (neg2 b378) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b477 : ¬ v 477 := u18x0 (d13340 v h) (neg2 b373) b544 (neg2 b34) b509 b8 (neg2 b208) b36 (neg2 b33) (neg2 b378) (neg2 b173) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 (neg2 b102) b294
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b281 : ¬ v 281 := u7x1 (d12894 v h) b8 (neg2 b341) (neg2 b378) b544 b4 (neg2 b85)
  have b413 : v 413 := u29x2 (d13339 v h) b477 b414 (neg2 b373) (neg2 b34) b509 b543 b599 b411 b8 b476 b345 (neg2 b20) (neg2 b94) b475 b555 b507 b36 (neg2 b33) (neg2 b7) b258 b148 (neg2 b3) (neg2 b85) (neg2 b2) b18 (neg2 b102) (neg2 b60) (neg2 b84)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13342 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 373 ∨ v 8 ∨ v 476 ∨ v 297 ∨ v 345 ∨ v 475 ∨ v 298 ∨ v 346 ∨ ¬ v 137 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b341 : ¬ v 341 := u9x1 (d13272 v h) b8 b373 b374 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13343 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 544 ∨ v 4 ∨ v 8 ∨ v 476 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : ¬ v 293 := u6x3 (d13319 v h) b8 b544 b546 (neg2 b378) (neg2 b85)
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13344 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 509 ∨ v 8 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b373 : ¬ v 373 := u19x0 (d13341 v h) (neg2 b34) b509 b8 b476 b475 (neg2 b208) b36 (neg2 b33) (neg2 b378) (neg2 b7) (neg2 b173) (neg2 b3) (neg2 b85) (neg2 b2) b18 (neg2 b102) (neg2 b60) (neg2 b84)
  have b414 : ¬ v 414 := u8x0 (d13343 v h) b544 b4 b8 b476 b475 (neg2 b378) (neg2 b85)
  have b413 : v 413 := u13x1 (d13342 v h) b414 b373 b8 b476 b297 b345 b475 b298 b346 (neg2 b137) (neg2 b60) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13345 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 8 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u8x0 (d13344 v h) b509 b8 b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b373 : v 373 := u13x2 (d13342 v h) b414 b413 b8 b476 b297 b345 b475 b298 b346 (neg2 b137) (neg2 b60) (neg2 b69)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  exact u6x6 (d13319 v h) b8 b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)

theorem d13346 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 78 ∨ v 81 ∨ v 546 ∨ v 602 ∨ ¬ v 509 ∨ v 163 ∨ v 543 ∨ v 599 ∨ v 476 ∨ ¬ v 27 ∨ v 248 ∨ ¬ v 20 ∨ v 475 ∨ v 36 ∨ ¬ v 33 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b612 : v 612 := u10x0 (d13273 v h) b81 b614 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b17 : ¬ v 17 := u14x8 (d13080 v h) b4 (neg2 b33) b78 b602 b546 b543 b599 (neg2 b509) b148 (neg2 b3) (neg2 b85) b18 (neg2 b60)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b99 : ¬ v 99 := u6x4 (d10248 v h) b12 (neg2 b305) b602 b600 b599
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d13347 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b509 : v 509 := u7x0 (d13345 v h) b8 b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b78 : ¬ v 78 := u3x1 h.g20.c1814 (neg2 b343) b8
  have b34 : ¬ v 34 := u26x0 (d13346 v h) b78 b81 b546 b602 (neg2 b509) b163 b543 b599 b476 (neg2 b27) b248 (neg2 b20) b475 b36 (neg2 b33) (neg2 b378) (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b18 (neg2 b102) (neg2 b60) b247
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b373 : v 373 := u13x2 (d13342 v h) b414 b413 b8 b476 b297 b345 b475 b298 b346 (neg2 b137) (neg2 b60) (neg2 b69)
  exact u24x24 (d13314 v h) b8 (neg2 b373) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299) b477 b475 (neg2 b27) b345 (neg2 b208) b346 b433 b413 b34 b476 (neg2 b7) (neg2 b3) (neg2 b85) (neg2 b2) b18 b159 (neg2 b60) (neg2 b84)

theorem d13348 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 373 ∨ ¬ v 34 ∨ v 509 ∨ ¬ v 8 ∨ v 253 ∨ ¬ v 20 ∨ v 507 ∨ v 36 ∨ ¬ v 7 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 72 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d13349 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 543 ∨ ¬ v 381 ∨ ¬ v 359 ∨ ¬ v 287 ∨ v 375 ∨ ¬ v 34 ∨ v 544 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 124 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  have b6 : v 6 := u6x0 (d10141 v h) (neg2 b287) b546 b544 b543 (neg2 b85)
  have b5 : v 5 := u11x6 (d10941 v h) (neg2 b287) b542 b375 b13 (neg2 b2) b124 (neg2 b84) (neg2 b75) (neg2 b34) (neg2 b381)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d13350 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 34 ∨ v 509 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u6x0 (d13347 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b323 : ¬ v 323 := u10x0 (d13262 v h) b540 b1 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b341 : ¬ v 341 := u17x0 (d13348 v h) (neg2 b373) (neg2 b34) b509 (neg2 b8) b253 (neg2 b20) b507 b36 (neg2 b7) (neg2 b3) b252 (neg2 b2) b444 (neg2 b102) (neg2 b72) (neg2 b84)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b295 : v 295 := u6x2 (d10028 v h) b89 b298 (neg2 b293) b297 b294
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b39 : ¬ v 39 := u17x0 (d13349 v h) b543 (neg2 b381) (neg2 b359) (neg2 b287) b375 (neg2 b34) b544 (neg2 b8) (neg2 b33) (neg2 b7) (neg2 b3) (neg2 b85) (neg2 b2) b124 (neg2 b75) (neg2 b84)
  have b508 : v 508 := u5x3 (d10125 v h) b39 (neg2 b359) b509 b507
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d13351 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 543 ∨ v 443 ∨ v 575 ∨ v 544 ∨ v 4 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : v 19 := u8x1 (d11247 v h) (neg2 b329) b443 b575 (neg2 b93) b576 b444 b18
  have b6 : v 6 := u9x2 (d8351 v h) (neg2 b329) b544 b444 b443 b4 b543 (neg2 b85) b18
  exact u4x4 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d13352 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 34 ∨ v 509 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b373 : ¬ v 373 := u8x0 (d13350 v h) (neg2 b34) b509 b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u6x0 (d13347 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b343 : v 343 := u6x2 (d10084 v h) b90 b342 (neg2 b341) b345 b346
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b22 : v 22 := u20x0 (d13259 v h) b1 b81 (neg2 b63) (neg2 b8) b477 b373 b475 b17 (neg2 b27) b253 (neg2 b20) b476 (neg2 b7) (neg2 b93) b252 b576 b444 (neg2 b60) (neg2 b84)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b329 : ¬ v 329 := u13x0 (d13351 v h) b543 b443 b575 b544 b4 (neg2 b8) (neg2 b20) (neg2 b93) (neg2 b85) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b413 : v 413 := u7x1 (d11073 v h) b414 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b30 : ¬ v 30 := u16x0 (d13263 v h) b375 b11 (neg2 b22) (neg2 b8) (neg2 b508) b373 b17 (neg2 b27) (neg2 b7) (neg2 b93) (neg2 b85) b576 b444 (neg2 b102) (neg2 b60)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b353 : ¬ v 353 := u5x1 (d10365 v h) b30 b477 b476 b475
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d13353 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 509 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u6x0 (d13347 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b373 : ¬ v 373 := u8x0 (d13350 v h) (neg2 b34) b509 b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u8x0 (d13352 v h) (neg2 b34) b509 b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b295 : v 295 := u6x2 (d10028 v h) b89 b298 (neg2 b293) b297 b294
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b414 : v 414 := u6x0 (d12721 v h) b373 (neg2 b82) b413 (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d13354 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u6x0 (d13347 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b34 : ¬ v 34 := u7x0 (d13353 v h) b509 b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d13355 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 442 ∨ ¬ v 66 ∨ ¬ v 382 ∨ v 81 ∨ v 526 ∨ ¬ v 8 ∨ v 253 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 7 ∨ v 252 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b442 : ¬ v 442 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b441 : v 441 := u5x4 (d9925 v h) (neg2 b66) (neg2 b382) b442 b16
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b48 : v 48 := u2x1 h.g25.c2270 (neg2 b441)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b44 : ¬ v 44 := u4x2 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b48)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  exact u5x5 (d9984 v h) b63 (neg2 b378) b36 b526 b525

theorem d13356 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b509 : v 509 := u6x0 (d13354 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u6x0 (d13347 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b343 : v 343 := u6x2 (d10084 v h) b90 b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b612 : v 612 := u10x0 (d13273 v h) b81 b614 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b329 : ¬ v 329 := u13x0 (d13351 v h) b543 b443 b575 b544 b4 (neg2 b8) (neg2 b20) (neg2 b93) (neg2 b85) b576 b444 b18
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b373 : ¬ v 373 := u13x0 (d13355 v h) b442 (neg2 b66) (neg2 b382) b81 b526 (neg2 b8) b253 b36 (neg2 b378) (neg2 b7) b252 (neg2 b72)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d13357 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u5x0 (d13312 v h) b36 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : v 8 := u6x0 (d13347 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b509 : v 509 := u6x0 (d13354 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b34 : ¬ v 34 := u6x0 (d13356 v h) b476 (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b373 : ¬ v 373 := u24x0 (d13315 v h) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299) b477 b475 (neg2 b27) b345 (neg2 b208) b346 b433 b413 b34 b476 (neg2 b7) (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b18 b159 (neg2 b60) (neg2 b84)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d13358 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b33 : v 33 := u5x0 (d13331 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u5x0 (d13338 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b476 : v 476 := u5x0 (d13357 v h) (neg2 b378) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b34 : v 34 := u6x1 (d13326 v h) (neg2 b208) (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  exact u10x10 (d13127 v h) (neg2 b34) (neg2 b33) b411 b79 b8 (neg2 b26) (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13359 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 297 ∨ v 345 ∨ v 298 ∨ v 346 ∨ v 476 ∨ v 343 ∨ v 295 ∨ v 475 ∨ ¬ v 85 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13360 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 509 ∨ v 345 ∨ v 508 ∨ v 346 ∨ v 36 ∨ ¬ v 34 ∨ v 343 ∨ ¬ v 137 ∨ v 342 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : v 507 := u5x4 (d10124 v h) b36 (neg2 b341) b509 b508
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  exact u5x5 (d7036 v h) (neg2 b90) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)

theorem d13361 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b8 : v 8 := u11x0 (d13359 v h) b297 b345 b298 b346 b476 b343 b295 b475 (neg2 b85) (neg2 b60)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b341 : ¬ v 341 := u11x0 (d13360 v h) b509 b345 b508 b346 b36 (neg2 b34) b343 (neg2 b137) b342 (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b33 : ¬ v 33 := u5x1 (d7014 v h) (neg2 b89) (neg2 b34) (neg2 b69) (neg2 b137)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d13362 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b509 : v 509 := u6x0 (d13361 v h) (neg2 b34) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b614 : v 614 := u10x2 (d13273 v h) b612 b81 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u3x1 h.g39.c3456 (neg2 b614) b36
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13363 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 341 ∨ ¬ v 208 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u10x10 (d13304 v h) b8 (neg2 b341) (neg2 b208) b373 b374 (neg2 b36) b34 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13364 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 509 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 257 ∨ v 34 ∨ v 79 ∨ ¬ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 192 ∨ v 182 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : v 507 := u18x7 (d13297 v h) (neg2 b8) (neg2 b20) b79 b509 (neg2 b36) b34 b257 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  exact u2x2 (d8437 v h) (neg2 b507) b33

theorem d13365 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 208 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : ¬ v 34 := u5x0 (d13362 v h) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b293 : ¬ v 293 := u13x3 (d13298 v h) (neg2 b208) b8 (neg2 b20) b295 b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 b159 (neg2 b60)
  have b341 : ¬ v 341 := u8x1 (d13363 v h) b8 (neg2 b208) (neg2 b36) b34 (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13366 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b34 : ¬ v 34 := u5x0 (d13362 v h) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u7x0 (d13365 v h) (neg2 b208) (neg2 b36) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b509 : v 509 := u17x1 (d13364 v h) (neg2 b8) (neg2 b20) (neg2 b36) b257 b34 b79 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b614 : ¬ v 614 := u11x0 (d13305 v h) b301 (neg2 b8) (neg2 b20) (neg2 b299) (neg2 b36) b34 b583 (neg2 b102) (neg2 b60) (neg2 b69)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d13367 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 22 ∨ v 8 ∨ ¬ v 36 ∨ v 34 ∨ v 78 ∨ ¬ v 93 ∨ v 159 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : v 20 := u3x2 h.g20.c1829 (neg2 b345) (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d13368 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 346 ∨ v 298 ∨ v 208 ∨ ¬ v 36 ∨ v 34 ∨ v 476 ∨ v 343 ∨ v 295 ∨ v 475 ∨ v 78 ∨ ¬ v 93 ∨ v 207 ∨ ¬ v 85 ∨ v 18 ∨ v 159 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b345 : ¬ v 345 := u9x0 (d13367 v h) (neg2 b22) b8 (neg2 b36) b34 b78 (neg2 b93) b159 (neg2 b75)
  have b297 : v 297 := u11x1 (d13359 v h) b8 b345 b298 b346 b476 b343 b295 b475 (neg2 b85) (neg2 b60)
  have b20 : v 20 := u3x2 h.g16.c1457 (neg2 b297) (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d13369 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 79 ∨ ¬ v 7 ∨ v 192 ∨ v 182 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  exact u11x11 (d12697 v h) b79 (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177

theorem d13370 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b34 : ¬ v 34 := u5x0 (d13362 v h) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u6x0 (d13366 v h) (neg2 b36) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b8 : v 8 := u18x0 (d13368 v h) b346 b298 b208 (neg2 b36) b34 b476 b343 b295 b475 b78 (neg2 b93) b207 (neg2 b85) b18 b159 (neg2 b60) b206
  have b100 : v 100 := u10x0 (d13369 v h) (neg2 b8) (neg2 b36) b79 (neg2 b7) b192 b182 b194 (neg2 b60) b177
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b10 : ¬ v 10 := u6x2 (d11097 v h) (neg2 b100) (neg2 b8) b243 (neg2 b173) b81
  have b509 : v 509 := u17x1 (d13364 v h) (neg2 b8) (neg2 b20) (neg2 b36) b257 b34 b79 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b95 : v 95 := u9x3 (d6796 v h) b81 b247 b252 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  exact u3x3 h.g17.c1504 (neg2 b303) (neg2 b95) b37

theorem d13372 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 8 ∨ v 248 ∨ ¬ v 20 ∨ v 257 ∨ v 81 ∨ ¬ v 7 ∨ v 258 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20) (neg2 b24)

theorem d13373 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : ¬ v 34 := u5x0 (d13362 v h) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b36 : ¬ v 36 := u5x0 (d13370 v h) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b8 : v 8 := u11x0 (d13359 v h) b297 b345 b298 b346 b476 b343 b295 b475 (neg2 b85) (neg2 b60)
  have b10 : ¬ v 10 := u10x0 (d13372 v h) (neg2 b8) b248 (neg2 b20) b257 b81 (neg2 b7) b258 (neg2 b60) b247
  have b9 : v 9 := u9x7 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b10 (neg2 b8)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d13374 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 8 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u4x0 (d13373 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u6x0 (d13326 v h) b34 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b50 : ¬ v 50 := u13x0 (d13164 v h) (neg2 b347) b375 b374 b349 (neg2 b29) b243 b373 (neg2 b476) (neg2 b26) b18 (neg2 b60) (neg2 b69)
  have b518 : v 518 := u10x1 (d13165 v h) b34 (neg2 b347) b379 (neg2 b22) b9 b540 (neg2 b102) (neg2 b60) (neg2 b69)
  exact u2x2 h.g30.c2596 (neg2 b518) b50

theorem d13375 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 36 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u4x0 (d13373 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b208 : ¬ v 208 := u6x0 (d13326 v h) b34 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : v 411 := u7x1 (d13128 v h) b34 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b347 : ¬ v 347 := u6x0 (d13374 v h) b8 b34 (neg2 b102) (neg2 b60) (neg2 b69)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b96 : v 96 := u2x1 h.g17.c1499 (neg2 b303)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b27 : ¬ v 27 := u4x1 h.g5.c456 (neg2 b26) (neg2 b42) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  exact u2x2 h.g26.c2275 b377 b61

theorem d13376 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u4x0 (d13373 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b7 : v 7 := u4x0 (d13253 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b208 : ¬ v 208 := u6x0 (d13326 v h) b34 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b8 : v 8 := u5x0 (d13375 v h) (neg2 b36) (neg2 b102) (neg2 b60) (neg2 b69)
  have b100 : v 100 := u10x0 (d13369 v h) (neg2 b8) (neg2 b36) b79 (neg2 b7) b192 b182 b194 (neg2 b60) b177
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b10 : ¬ v 10 := u6x2 (d11097 v h) (neg2 b100) (neg2 b8) b243 (neg2 b173) b81
  have b509 : v 509 := u18x3 (d13297 v h) (neg2 b8) (neg2 b20) b79 (neg2 b36) b34 b257 b507 (neg2 b7) (neg2 b93) (neg2 b3) b192 b182 b576 b444 (neg2 b102) (neg2 b60) b177
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b95 : v 95 := u9x3 (d6796 v h) b81 b247 b252 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  exact u7x7 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b303 b304

theorem d13377 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b378 : ¬ v 378 := u4x0 (d13358 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b476 : v 476 := u4x0 (d13373 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b36 : ¬ v 36 := u4x0 (d13376 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : v 34 := u6x1 (d13326 v h) (neg2 b208) (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b33 : ¬ v 33 := u10x1 (d13127 v h) (neg2 b34) b411 b79 b8 (neg2 b26) (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b23 : ¬ v 23 := u4x1 h.g4.c362 (neg2 b22) (neg2 b38) (neg2 b39)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  exact u3x3 h.g26.c2297 (neg2 b443) (neg2 b381) b23

theorem d13378 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 378 ∨ v 544 ∨ v 4 ∨ v 373 ∨ v 8 ∨ v 7 ∨ v 476 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b414 : ¬ v 414 := u8x0 (d13343 v h) b544 b4 b8 b476 b475 (neg2 b378) (neg2 b85)
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13379 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 8 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b378 : v 378 := u13x1 (d12916 v h) b20 b7 b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) b1 (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b475 : v 475 := u10x0 (d13378 v h) (neg2 b378) b544 b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b101 : v 101 := u9x0 (d12950 v h) b20 b7 b80 b222 (neg2 b2) (neg2 b18) (neg2 b60) b212
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  exact u12x12 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 (neg2 b86) b443 b19 b27

theorem d13380 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 586 ∨ v 475 ∨ ¬ v 378 ∨ v 576 ∨ v 444 ∨ v 26 ∨ ¬ v 173 ∨ v 8 ∨ v 7 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b281 : ¬ v 281 := u6x0 (d10213 v h) b26 b582 b579 (neg2 b94) b580
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b38 : ¬ v 38 := u5x2 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b95) (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b17 : v 17 := u10x6 (d13187 v h) b22 (neg2 b305) b477 (neg2 b27) b475 b476 (neg2 b93) b576 b444
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  exact u6x6 (d10216 v h) b38 (neg2 b305) b586 (neg2 b95) b584 b583

theorem d13381 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 475 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b508 : ¬ v 508 := u5x3 (d10494 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : v 173 := u6x0 (d13379 v h) b8 (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b477 : v 477 := u13x0 (d13380 v h) b586 b475 (neg2 b378) b576 b444 b26 (neg2 b173) b8 b7 b476 (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b65 : ¬ v 65 := u3x1 h.g23.c2054 (neg2 b373) b13
  have b540 : v 540 := u10x2 (d6137 v h) (neg2 b293) (neg2 b84) b28 b579 b13 (neg2 b94) b539 b580 b7
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b583 : v 583 := u5x4 (d10215 v h) b311 b586 (neg2 b95) b584
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  exact u2x2 (d8439 v h) (neg2 b583) b33

theorem d13382 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : v 173 := u6x0 (d13379 v h) b8 (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b509 : v 509 := u8x0 (d13381 v h) b475 (neg2 b378) b8 (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b578 : ¬ v 578 := u3x0 h.g35.c3079 (neg2 b353) b22
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d13383 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 21 ∨ ¬ v 173 ∨ ¬ v 29 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  exact u2x2 (d8425 v h) b17 (neg2 b443)

theorem d13384 (v : Nat → Prop) (h : Inputs v) : v 99 ∨ v 78 ∨ v 18 ∨ v 26 ∨ ¬ v 21 ∨ v 148 ∨ ¬ v 29 ∨ v 153 ∨ ¬ v 74 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : ¬ v 99 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d13385 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b173 : v 173 := u6x0 (d13379 v h) b8 (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b378 : ¬ v 378 := u7x1 (d13382 v h) b475 b8 (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13386 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 379 ∨ v 10 ∨ v 9 ∨ v 373 ∨ v 544 ∨ v 4 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b413 : v 413 := u8x4 (d11484 v h) (neg2 b347) b10 b9 (neg2 b379) (neg2 b137) b373 (neg2 b69)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13387 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b8 : v 8 := u5x0 (d13385 v h) (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c233 (neg2 b8) (neg2 b34) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b378 : v 378 := u13x1 (d12916 v h) b20 b7 b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) b1 (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d13388 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 59 ∨ v 539 ∨ v 58 ∨ v 17 ∨ v 5 ∨ v 339 ∨ ¬ v 20 ∨ v 19 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  exact u11x11 (d11999 v h) b22 b539 b11 b5 b58 b17 b575 b19 (neg2 b84) b339 (neg2 b59)

theorem d13389 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ v 58 ∨ v 444 ∨ v 17 ∨ v 6 ∨ v 26 ∨ v 5 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 19 ∨ ¬ v 93 ∨ v 113 ∨ ¬ v 29 ∨ v 153 ∨ ¬ v 36 ∨ ¬ v 85 ∨ v 336 ∨ v 288 ∨ ¬ v 74 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : v 124 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  have b98 : v 98 := u2x1 h.g8.c695 (neg2 b124)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b78 : ¬ v 78 := u10x0 (d6357 v h) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d13390 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b8 : v 8 := u5x0 (d13385 v h) (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b173 : v 173 := u5x0 (d13387 v h) (neg2 b34) b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b375 : ¬ v 375 := u9x0 (d13225 v h) (neg2 b27) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b124 : ¬ v 124 := u22x0 (d13389 v h) b58 b444 b17 b6 b26 b5 (neg2 b20) (neg2 b21) (neg2 b27) (neg2 b35) b19 (neg2 b93) b113 (neg2 b29) b153 (neg2 b36) (neg2 b85) b336 b288 (neg2 b74) (neg2 b73)
  have b62 : ¬ v 62 := u14x4 (d13141 v h) (neg2 b208) (neg2 b20) b475 b58 (neg2 b36) b476 b33 b17 b7 (neg2 b173) b124 (neg2 b60) (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  exact u13x13 (d13388 v h) (neg2 b38) (neg2 b59) b539 b58 b17 b5 b339 (neg2 b20) b19 (neg2 b34) (neg2 b36) (neg2 b2) (neg2 b84)

theorem d13391 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 375 ∨ v 173 ∨ v 88 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b21 : v 21 := u13x2 (d9005 v h) b102 b81 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u8x8 (d6175 v h) b102 b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)

theorem d13392 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 27 ∨ v 583 ∨ v 444 ∨ v 443 ∨ v 35 ∨ v 507 ∨ v 475 ∨ v 508 ∨ v 584 ∨ v 476 ∨ ¬ v 29 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b477 : ¬ v 477 := u3x0 h.g28.c2437 (neg2 b287) b27
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d13393 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 64 ∨ v 443 ∨ v 35 ∨ ¬ v 378 ∨ v 475 ∨ v 544 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 172 ∨ v 8 ∨ v 34 ∨ v 476 ∨ ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b546 : ¬ v 546 := u11x1 (d12934 v h) (neg2 b64) b413 b445 b411 b443 (neg2 b3) b4 (neg2 b17) (neg2 b137) (neg2 b172)
  exact u6x6 (d13319 v h) b8 b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)

theorem d13394 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 475 ∨ v 173 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b7 : v 7 := u10x6 (d13378 v h) b475 (neg2 b378) b544 b4 b373 b8 b476 (neg2 b137) (neg2 b69)
  have b414 : ¬ v 414 := u8x0 (d13343 v h) b544 b4 b8 b476 b475 (neg2 b378) (neg2 b85)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u6x0 (d13391 v h) b375 b173 b88 (neg2 b60) (neg2 b69)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b509 : ¬ v 509 := u17x0 (d13393 v h) (neg2 b64) b443 b35 (neg2 b378) b475 b544 (neg2 b17) b4 (neg2 b172) b8 b34 b476 (neg2 b208) (neg2 b3) (neg2 b137) (neg2 b243)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b27 : v 27 := u13x1 (d13392 v h) b509 b583 b444 b443 b35 b507 b475 b508 b584 b476 (neg2 b29) (neg2 b95)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b281 : ¬ v 281 := u9x0 (d12977 v h) b475 b26 b544 b4 (neg2 b378) b8 b476 (neg2 b85)
  have b379 : ¬ v 379 := u9x1 (d13386 v h) (neg2 b347) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d13395 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 173 ∨ v 88 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  exact u6x6 (d13391 v h) (neg2 b444) b375 b173 b88 (neg2 b60) (neg2 b69)

theorem d13396 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 81 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 2 ∨ v 254 ∨ v 249 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d13397 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 257 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 2 ∨ v 259 ∨ v 254 ∨ v 249 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b21 : ¬ v 21 := u14x0 (d13396 v h) b81 (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b3) b252 (neg2 b2) b254 b249 (neg2 b72) (neg2 b57) b247
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d13398 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  exact u7x7 (d13394 v h) (neg2 b378) b475 b173 b8 b476 (neg2 b60) (neg2 b69)

theorem d13400 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b414 : ¬ v 414 := u8x0 (d13343 v h) b544 b4 b8 b476 b475 (neg2 b378) (neg2 b85)
  have b281 : ¬ v 281 := u9x0 (d12977 v h) b475 b26 b544 b4 (neg2 b378) b8 b476 (neg2 b85)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b373 : v 373 := u10x4 (d13378 v h) b475 (neg2 b378) b544 b4 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b6 : v 6 := u5x1 (d10427 v h) (neg2 b61) b414 b413 b411
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b347 : v 347 := u10x3 (d11706 v h) (neg2 b35) (neg2 b81) b63 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d13401 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  exact u10x10 (d13378 v h) b475 (neg2 b378) b544 b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)

theorem d13402 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ ¬ v 444 ∨ ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u8x0 (d13401 v h) b373 b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b596 : ¬ v 596 := u3x0 h.g37.c3278 (neg2 b64) b11
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b98 : ¬ v 98 := u11x1 (d13132 v h) b596 b1 b373 b297 b475 (neg2 b378) b476 b7 b294 (neg2 b84)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b25 : v 25 := u6x4 (d9793 v h) b58 (neg2 b74) b119 b117 b118
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d13403 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b373 : v 373 := u8x0 (d13402 v h) (neg2 b444) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b17 : v 17 := u3x2 h.g26.c2301 (neg2 b444) (neg2 b59)
  exact u9x9 (d13400 v h) (neg2 b17) (neg2 b5) (neg2 b61) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)

theorem d13405 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 379 ∨ v 540 ∨ v 583 ∨ v 1 ∨ v 539 ∨ v 580 ∨ v 7 ∨ v 9 ∨ v 579 ∨ v 475 ∨ v 37 ∨ v 28 ∨ ¬ v 173 ∨ v 584 ∨ v 476 ∨ ¬ v 94 ∨ ¬ v 95 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b293 : ¬ v 293 := u7x2 (d12746 v h) b9 (neg2 b379) b7 b1 (neg2 b347) (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b38 : v 38 := u6x0 (d10216 v h) (neg2 b305) b586 (neg2 b95) b584 b583
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u6x6 (d10211 v h) b30 (neg2 b305) b582 b579 (neg2 b94) b580

theorem d13406 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b373 : v 373 := u8x1 (d13401 v h) b4 b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : ¬ v 347 := u19x0 (d13405 v h) (neg2 b379) b540 b583 b1 b539 b580 b7 b9 b579 b475 b37 b28 (neg2 b173) b584 b476 (neg2 b94) (neg2 b95) (neg2 b84)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b81 : ¬ v 81 := u8x7 (d4189 v h) b63 b518 b34 (neg2 b18) b514 b33 (neg2 b17)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b268 : v 268 := u6x2 (d9896 v h) b81 (neg2 b76) b267 b45 b269
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u2x2 h.g14.c1260 (neg2 b268) b47

theorem d13408 (v : Nat → Prop) (h : Inputs v) : v 586 ∨ ¬ v 373 ∨ ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b586 : ¬ v 586 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b17 : ¬ v 17 := u7x0 (d13406 v h) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u7x0 (d13403 v h) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b477 : v 477 := u13x0 (d13380 v h) b586 b475 (neg2 b378) b576 b444 b26 (neg2 b173) b8 b7 b476 (neg2 b60) (neg2 b69)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d13410 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 379 ∨ v 10 ∨ v 373 ∨ v 9 ∨ v 37 ∨ v 34 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b413 : v 413 := u8x4 (d11484 v h) (neg2 b347) b10 b9 (neg2 b379) (neg2 b137) b373 (neg2 b69)
  have b281 : ¬ v 281 := u6x0 (d10221 v h) b34 b586 (neg2 b95) b584 b583
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13411 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u8x0 (d13401 v h) b373 b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c178 (neg2 b4) (neg2 b18) (neg2 b21)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b347 : ¬ v 347 := u9x0 (d13410 v h) (neg2 b379) b10 b373 b9 b37 b34 (neg2 b60) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d13412 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u7x0 (d13403 v h) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u7x0 (d13406 v h) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b373 : v 373 := u7x0 (d13411 v h) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b586 : v 586 := u8x0 (d13408 v h) (neg2 b373) (neg2 b18) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b347 : ¬ v 347 := u3x1 h.g36.c3160 (neg2 b586) b37
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13413 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b281 : ¬ v 281 := u6x0 (d10221 v h) b34 b586 (neg2 b95) b584 b583
  have b477 : v 477 := u13x0 (d13380 v h) b586 b475 (neg2 b378) b576 b444 b26 (neg2 b173) b8 b7 b476 (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  exact u6x6 (d13319 v h) b8 b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)

theorem d13414 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 5 ∨ ¬ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b347 : ¬ v 347 := u10x0 (d13413 v h) b10 (neg2 b5) (neg2 b373) b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  exact u5x5 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b95) (neg2 b94)

theorem d13415 (v : Nat → Prop) (h : Inputs v) : v 586 ∨ v 443 ∨ v 583 ∨ v 26 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b586 : ¬ v 586 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b477 : v 477 := u13x0 (d13380 v h) b586 b475 (neg2 b378) b576 b444 b26 (neg2 b173) b8 b7 b476 (neg2 b60) (neg2 b69)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d13416 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b10 : v 10 := u9x0 (d13414 v h) (neg2 b5) (neg2 b373) b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b586 : v 586 := u10x0 (d13415 v h) b443 b583 b26 b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b347 : ¬ v 347 := u3x1 h.g36.c3160 (neg2 b586) b37
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13417 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 10 ∨ ¬ v 17 ∨ v 62 ∨ ¬ v 373 ∨ v 18 ∨ v 543 ∨ v 411 ∨ v 37 ∨ ¬ v 20 ∨ v 148 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 95 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b299 : ¬ v 299 := u6x1 (d10219 v h) b37 b586 (neg2 b95) b584 b583
  have b281 : ¬ v 281 := u6x0 (d10221 v h) b34 b586 (neg2 b95) b584 b583
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b38 : ¬ v 38 := u15x1 (d13007 v h) (neg2 b36) b544 b414 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  exact u6x6 (d10216 v h) b38 (neg2 b305) b586 (neg2 b95) b584 b583

theorem d13418 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 62 ∨ ¬ v 373 ∨ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ v 8 ∨ v 34 ∨ v 476 ∨ ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 243 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b347 : ¬ v 347 := u18x0 (d13417 v h) b10 (neg2 b17) b62 (neg2 b373) b18 b543 b411 b37 (neg2 b20) b148 b34 (neg2 b36) (neg2 b3) (neg2 b85) (neg2 b2) (neg2 b95) (neg2 b60)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  exact u5x5 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b95) (neg2 b94)

theorem d13420 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 311 ∨ v 443 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 173 ∨ ¬ v 29 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d13421 (v : Nat → Prop) (h : Inputs v) : v 583 ∨ v 586 ∨ v 414 ∨ v 17 ∨ ¬ v 373 ∨ v 576 ∨ v 444 ∨ v 543 ∨ v 411 ∨ ¬ v 21 ∨ ¬ v 173 ∨ v 8 ∨ v 34 ∨ v 476 ∨ ¬ v 29 ∨ ¬ v 208 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 95 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b583 : ¬ v 583 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b281 : ¬ v 281 := u6x0 (d10221 v h) b34 b586 (neg2 b95) b584 b583
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b477 : ¬ v 477 := u8x0 (d13420 v h) (neg2 b311) b443 b444 (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b38 : v 38 := u6x0 (d10216 v h) (neg2 b305) b586 (neg2 b95) b584 b583
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13422 (v : Nat → Prop) (h : Inputs v) : v 586 ∨ ¬ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b586 : ¬ v 586 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b5 : ¬ v 5 := u8x0 (d13416 v h) (neg2 b373) b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b17 : ¬ v 17 := u15x0 (d13418 v h) b62 (neg2 b373) b18 (neg2 b378) (neg2 b173) b8 b34 b476 (neg2 b208) (neg2 b3) (neg2 b85) (neg2 b2) (neg2 b243) (neg2 b60)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b583 : v 583 := u20x0 (d13421 v h) b586 b414 b17 (neg2 b373) b576 b444 b543 b411 (neg2 b21) (neg2 b173) b8 b34 b476 (neg2 b29) (neg2 b208) (neg2 b85) (neg2 b2) (neg2 b95) (neg2 b60)
  have b82 : ¬ v 82 := u2x1 h.g35.c3129 (neg2 b583)
  have b78 : ¬ v 78 := u2x1 h.g35.c3125 (neg2 b583)
  have b379 : ¬ v 379 := u3x1 h.g36.c3135 (neg2 b583) b37
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b477 : v 477 := u13x0 (d13380 v h) b586 b475 (neg2 b378) b576 b444 b26 (neg2 b173) b8 b7 b476 (neg2 b60) (neg2 b69)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  exact u7x7 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b297 b294

theorem d13423 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b5 : ¬ v 5 := u8x0 (d13416 v h) (neg2 b373) b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b17 : ¬ v 17 := u15x0 (d13418 v h) b62 (neg2 b373) b18 (neg2 b378) (neg2 b173) b8 b34 b476 (neg2 b208) (neg2 b3) (neg2 b85) (neg2 b2) (neg2 b243) (neg2 b60)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b586 : v 586 := u8x0 (d13422 v h) (neg2 b373) b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b347 : ¬ v 347 := u3x1 h.g36.c3160 (neg2 b586) b37
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13424 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 583 ∨ v 10 ∨ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 37 ∨ v 34 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b281 : ¬ v 281 := u6x0 (d10221 v h) b34 b586 (neg2 b95) b584 b583
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13425 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 373 ∨ v 7 ∨ ¬ v 378 ∨ v 507 ∨ v 37 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 34 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b347 : ¬ v 347 := u10x0 (d13424 v h) b583 b10 b373 b7 (neg2 b378) b37 b34 (neg2 b60) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d13426 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u7x0 (d13423 v h) b7 (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u11x0 (d13425 v h) b373 b7 (neg2 b378) b507 b37 (neg2 b20) (neg2 b21) b34 (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u9x0 (d13225 v h) (neg2 b27) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d13427 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 575 ∨ ¬ v 373 ∨ v 9 ∨ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ v 8 ∨ v 34 ∨ v 476 ∨ ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 138 ∨ ¬ v 243 ∨ v 274 ∨ v 269 ∨ v 254 ∨ v 249 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b62 : v 62 := u15x1 (d13418 v h) (neg2 b17) (neg2 b373) b18 (neg2 b378) (neg2 b173) b8 b34 b476 (neg2 b208) (neg2 b3) (neg2 b85) (neg2 b2) (neg2 b243) (neg2 b60)
  have b443 : v 443 := u10x1 (d13085 v h) b19 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b44 : ¬ v 44 := u12x1 (d11649 v h) (neg2 b443) b138 b321 (neg2 b36) (neg2 b29) (neg2 b95) b274 b269 b254 (neg2 b20) (neg2 b21)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d13428 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 9 ∨ v 5 ∨ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ v 8 ∨ v 34 ∨ v 476 ∨ ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 138 ∨ ¬ v 243 ∨ v 274 ∨ v 269 ∨ v 254 ∨ v 249 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b17 : ¬ v 17 := u21x0 (d13427 v h) b575 (neg2 b373) b9 b18 (neg2 b378) (neg2 b173) b8 b34 b476 (neg2 b208) (neg2 b3) (neg2 b2) b138 (neg2 b243) b274 b269 b254 b249 (neg2 b60) b247
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b586 : v 586 := u20x1 (d13421 v h) b583 b414 b17 (neg2 b373) b576 b444 b543 b411 (neg2 b21) (neg2 b173) b8 b34 b476 (neg2 b29) (neg2 b208) (neg2 b85) (neg2 b2) (neg2 b95) (neg2 b60)
  have b347 : ¬ v 347 := u3x1 h.g36.c3160 (neg2 b586) b37
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13429 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 583 ∨ v 10 ∨ v 373 ∨ v 9 ∨ v 411 ∨ v 37 ∨ v 34 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b379 : ¬ v 379 := u9x1 (d13410 v h) (neg2 b347) b10 b373 b9 b37 b34 (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u6x0 (d10221 v h) b34 b586 (neg2 b95) b584 b583
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d13430 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 373 ∨ v 9 ∨ v 411 ∨ v 507 ∨ v 37 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 34 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b347 : ¬ v 347 := u10x0 (d13429 v h) b583 b10 b373 b9 b411 b37 b34 (neg2 b60) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b323 : ¬ v 323 := u3x1 h.g36.c3156 (neg2 b586) b33
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  exact u2x2 h.g29.c2527 b379 b63

theorem d13431 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 58 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 113 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 118 ∨ ¬ v 36 ∨ v 123 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b25 : v 25 := u6x4 (d9793 v h) b58 (neg2 b74) b119 b117 b118
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d13432 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b18 : ¬ v 18 := u6x0 (d13412 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b7 : v 7 := u6x0 (d13426 v h) (neg2 b378) b8 b476 (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u20x0 (d13428 v h) b9 b5 b18 (neg2 b378) (neg2 b173) b8 b34 b476 (neg2 b208) (neg2 b3) (neg2 b2) b138 (neg2 b243) b274 b269 b254 b249 (neg2 b60) b247
  have b17 : ¬ v 17 := u11x0 (d13430 v h) b373 b9 b411 b507 b37 (neg2 b20) (neg2 b21) b34 (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d13433 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 81 ∨ ¬ v 62 ∨ ¬ v 35 ∨ v 19 ∨ ¬ v 93 ∨ v 8 ∨ v 272 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b443 : v 443 := u10x1 (d13085 v h) b19 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b44 : ¬ v 44 := u12x1 (d11649 v h) (neg2 b443) b138 b321 (neg2 b36) (neg2 b29) (neg2 b95) b274 b269 b254 (neg2 b20) (neg2 b21)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b426 : v 426 := u5x3 (d9911 v h) (neg2 b62) b376 b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52)
  have b273 : v 273 := u6x2 (d9900 v h) b81 (neg2 b77) b272 b53 b274
  exact u2x2 h.g14.c1274 (neg2 b273) b55

theorem d13435 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 13 ∨ ¬ v 18 ∨ v 81 ∨ ¬ v 21 ∨ v 267 ∨ ¬ v 2 ∨ v 269 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b268 : v 268 := u6x2 (d9896 v h) b81 (neg2 b76) b267 b45 b269
  exact u2x2 h.g14.c1260 (neg2 b268) b47

theorem d13436 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 378 ∨ ¬ v 21 ∨ v 88 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 274 ∨ v 269 ∨ v 249 ∨ ¬ v 60 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b42 : ¬ v 42 := u9x0 (d13435 v h) (neg2 b13) (neg2 b18) b81 (neg2 b21) b267 (neg2 b2) b269 (neg2 b76)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b486 : v 486 := u5x4 (d9955 v h) (neg2 b60) b378 b485 b26
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b273 : v 273 := u6x2 (d9900 v h) b81 (neg2 b77) b272 b53 b274
  exact u2x2 h.g14.c1274 (neg2 b273) b55

theorem d13437 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 7 ∨ ¬ v 62 ∨ v 475 ∨ v 297 ∨ v 345 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13438 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 18 ∨ v 378 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 173 ∨ v 8 ∨ v 476 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 123 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b98 : ¬ v 98 := u9x0 (d13437 v h) b7 (neg2 b62) b475 b297 b345 b476 (neg2 b60) (neg2 b84)
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b17 : v 17 := u15x2 (d13431 v h) b98 b58 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b33 : v 33 := u14x2 (d13045 v h) (neg2 b208) b378 (neg2 b36) (neg2 b62) b8 (neg2 b20) b476 b7 (neg2 b173) b18 b124 (neg2 b60) (neg2 b84)
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d13439 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 540 ∨ v 583 ∨ v 539 ∨ v 10 ∨ v 9 ∨ v 18 ∨ v 349 ∨ v 78 ∨ v 37 ∨ ¬ v 20 ∨ v 148 ∨ v 584 ∨ ¬ v 36 ∨ ¬ v 95 ∨ v 348 ∨ ¬ v 73 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b352 : v 352 := u7x2 (d10092 v h) b9 (neg2 b84) (neg2 b347) b349 b351 b348
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b99 : ¬ v 99 := u3x1 h.g21.c1880 (neg2 b352) b10
  have b38 : v 38 := u6x0 (d10216 v h) (neg2 b305) b586 (neg2 b95) b584 b583
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d13440 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b378 : ¬ v 378 := u5x0 (d13432 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b18 : ¬ v 18 := u11x0 (d13436 v h) b378 (neg2 b21) b88 (neg2 b29) (neg2 b2) b274 b269 b249 (neg2 b60) b247
  have b7 : v 7 := u14x0 (d13438 v h) b18 b378 (neg2 b21) (neg2 b35) (neg2 b173) b8 b476 (neg2 b29) (neg2 b36) (neg2 b208) b123 (neg2 b60) (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b373 : ¬ v 373 := u10x0 (d13433 v h) b81 (neg2 b62) (neg2 b35) b19 (neg2 b93) b8 b272 (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b411 : v 411 := u11x3 (d13430 v h) (neg2 b17) b373 b9 b507 b37 (neg2 b20) (neg2 b21) b34 (neg2 b60) (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b347 : ¬ v 347 := u18x0 (d13439 v h) b540 b583 b539 b10 b9 b18 b349 b78 b37 (neg2 b20) b148 b584 (neg2 b36) (neg2 b95) b348 (neg2 b73) (neg2 b84)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b304 : v 304 := u7x6 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b303
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b99 : ¬ v 99 := u3x1 h.g17.c1508 (neg2 b304) b10
  have b159 : v 159 := u13x11 (d13298 v h) (neg2 b208) b8 (neg2 b20) (neg2 b293) b295 b78 (neg2 b36) b34 (neg2 b173) (neg2 b85) b18 (neg2 b60)
  exact u2x2 h.g9.c833 (neg2 b159) b99

theorem d13441 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b173 : v 173 := u5x0 (d13398 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b378 : ¬ v 378 := u5x0 (d13432 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b18 : ¬ v 18 := u11x0 (d13436 v h) b378 (neg2 b21) b88 (neg2 b29) (neg2 b2) b274 b269 b249 (neg2 b60) b247
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b7 : v 7 := u14x0 (d13438 v h) b18 b378 (neg2 b21) (neg2 b35) (neg2 b173) b8 b476 (neg2 b29) (neg2 b36) (neg2 b208) b123 (neg2 b60) (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b17 : ¬ v 17 := u5x0 (d13440 v h) b8 b476 (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d13442 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b8 : v 8 := u4x0 (d13441 v h) b476 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  exact u8x8 (d4189 v h) b63 b518 b34 (neg2 b18) b514 b33 (neg2 b17) (neg2 b81)

theorem d13443 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 543 ∨ v 576 ∨ v 444 ∨ v 544 ∨ v 17 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 173 ∨ v 583 ∨ v 584 ∨ v 476 ∨ ¬ v 29 ∨ ¬ v 208 ∨ ¬ v 85 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b477 : ¬ v 477 := u8x0 (d13420 v h) (neg2 b311) b443 b444 (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b38 : v 38 := u6x0 (d10216 v h) (neg2 b305) b586 (neg2 b95) b584 b583
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13444 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 544 ∨ v 17 ∨ v 10 ∨ v 6 ∨ ¬ v 173 ∨ v 583 ∨ v 507 ∨ v 508 ∨ v 584 ∨ v 476 ∨ ¬ v 208 ∨ ¬ v 85 ∨ ¬ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b475 : ¬ v 475 := u5x0 (d13383 v h) (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b347 : ¬ v 347 := u16x0 (d13443 v h) b543 b576 b444 b544 b17 b10 (neg2 b21) (neg2 b173) b583 b584 b476 (neg2 b29) (neg2 b208) (neg2 b85) (neg2 b95)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u6x0 (d10368 v h) b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13445 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u4x0 (d13441 v h) b476 (neg2 b60) (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : v 173 := u5x0 (d13442 v h) (neg2 b378) b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b59 : ¬ v 59 := u14x0 (d13444 v h) b544 b17 b10 b6 (neg2 b173) b583 b507 b508 b584 b476 (neg2 b208) (neg2 b85) (neg2 b243)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b347 : ¬ v 347 := u10x0 (d13424 v h) b583 b10 b373 b7 (neg2 b378) b37 b34 (neg2 b60) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d13446 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 576 ∨ v 444 ∨ v 18 ∨ v 443 ∨ v 575 ∨ v 19 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d13447 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u5x0 (d13442 v h) (neg2 b378) b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u4x0 (d13441 v h) b476 (neg2 b60) (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b18 : ¬ v 18 := u5x0 (d13445 v h) (neg2 b378) b476 (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b544 : ¬ v 544 := u7x0 (d13318 v h) b411 (neg2 b373) b414 b413 (neg2 b2) (neg2 b60)
  exact u14x14 (d13444 v h) (neg2 b59) b544 b17 b10 b6 (neg2 b173) b583 b507 b508 b584 b476 (neg2 b208) (neg2 b85) (neg2 b243)

theorem d13448 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b8 : v 8 := u4x0 (d13441 v h) b476 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b173 : v 173 := u5x0 (d13442 v h) (neg2 b378) b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b18 : ¬ v 18 := u5x0 (d13445 v h) (neg2 b378) b476 (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b7 : v 7 := u5x0 (d13447 v h) (neg2 b378) b476 (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b59 : ¬ v 59 := u14x0 (d13444 v h) b544 b17 b10 b6 (neg2 b173) b583 b507 b508 b584 b476 (neg2 b208) (neg2 b85) (neg2 b243)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d13449 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b378 : ¬ v 378 := u4x0 (d13448 v h) b476 (neg2 b60) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b34 : ¬ v 34 := u4x0 (d13390 v h) b476 (neg2 b60) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  exact u16x16 (d13397 v h) b81 (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247

theorem d13450 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b8 : v 8 := u4x0 (d13441 v h) b476 (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u4x0 (d13448 v h) b476 (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b173 : v 173 := u4x0 (d13449 v h) b476 (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b7 : v 7 := u9x1 (d13437 v h) (neg2 b98) (neg2 b62) b475 b297 b345 b476 (neg2 b60) (neg2 b84)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d13452 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 548 ∨ v 576 ∨ v 547 ∨ v 443 ∨ v 575 ∨ v 21 ∨ v 444 ∨ v 19 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b287 : ¬ v 287 := u9x0 (d10629 v h) b576 b575 b550 b578 b19 (neg2 b75) b548 b547
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13453 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 547 ∨ v 508 ∨ v 443 ∨ v 575 ∨ v 21 ∨ v 444 ∨ v 19 ∨ ¬ v 86 ∨ v 507 ∨ ¬ v 62 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b347 : ¬ v 347 := u10x0 (d13452 v h) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b335 : ¬ v 335 := u3x1 h.g32.c2779 (neg2 b550) b19
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d13454 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b476 : v 476 := u3x0 (d13450 v h) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b507 : ¬ v 507 := u4x3 h.g42.c3928 (neg2 b208) (neg2 b243) (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b444 : ¬ v 444 := u5x0 (d13395 v h) b173 b88 (neg2 b60) (neg2 b69)
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b547 : ¬ v 547 := u2x0 h.g31.c2749 (neg2 b81)
  have b20 : v 20 := u12x0 (d13453 v h) b547 b508 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d13455 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : ¬ v 102 := u3x0 (d13377 v h) (neg2 b60) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b476 : v 476 := u3x0 (d13450 v h) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b507 : ¬ v 507 := u4x3 h.g42.c3928 (neg2 b208) (neg2 b243) (neg2 b476)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b173 : v 173 := u3x0 (d13454 v h) (neg2 b60) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b373 : ¬ v 373 := u10x0 (d13433 v h) b81 (neg2 b62) (neg2 b35) b19 (neg2 b93) b8 b272 (neg2 b60) (neg2 b69)
  exact u11x11 (d13430 v h) (neg2 b17) b373 b9 b411 b507 b37 (neg2 b20) (neg2 b21) b34 (neg2 b60) (neg2 b69)

theorem d13456 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 288 ∨ v 63 ∨ v 291 ∨ v 292 ∨ v 33 ∨ v 21 ∨ v 89 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b289 : v 289 := u6x3 (d10021 v h) b89 b292 b291 b288 (neg2 b287)
  have b82 : ¬ v 82 := u10x2 (d12125 v h) b299 b63 (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b33 (neg2 b6) (neg2 b18)
  exact u2x2 h.g16.c1394 (neg2 b289) b82

theorem d13457 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 377 ∨ v 291 ∨ v 292 ∨ ¬ v 34 ∨ v 123 ∨ v 7 ∨ v 188 ∨ ¬ v 378 ∨ v 189 ∨ v 21 ∨ v 124 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u3x0 h.g27.c2420 (neg2 b377) b27
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b26 : ¬ v 26 := u9x4 (d12817 v h) (neg2 b34) (neg2 b30) b58 (neg2 b17) b123 (neg2 b18) b124 (neg2 b75)
  have b445 : ¬ v 445 := u14x0 (d13456 v h) b288 b63 b291 b292 b33 b21 b89 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b5) (neg2 b2)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13459 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 340 ∨ v 292 ∨ ¬ v 34 ∨ v 123 ∨ v 7 ∨ ¬ v 94 ∨ ¬ v 378 ∨ v 189 ∨ v 21 ∨ v 124 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b377 : ¬ v 377 := u16x1 (d13457 v h) b27 b291 b292 (neg2 b34) b123 b7 b188 (neg2 b378) b189 b21 b124 b20 b476 b173 (neg2 b69)
  have b61 : ¬ v 61 := u9x0 (d5918 v h) b444 (neg2 b86) b339 b291 b292 b340 b443 b19
  exact u2x2 h.g26.c2275 b377 b61

theorem d13460 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 276 ∨ v 63 ∨ v 279 ∨ v 9 ∨ v 280 ∨ v 33 ∨ v 444 ∨ v 443 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b82 : ¬ v 82 := u10x2 (d12125 v h) b299 b63 (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b33 (neg2 b6) (neg2 b18)
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  exact u2x2 h.g15.c1304 (neg2 b277) b82

theorem d13461 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 123 ∨ v 7 ∨ ¬ v 94 ∨ ¬ v 29 ∨ ¬ v 378 ∨ v 189 ∨ v 21 ∨ ¬ v 102 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b27 : v 27 := u15x0 (d13459 v h) b340 b292 (neg2 b34) b123 b7 (neg2 b94) (neg2 b378) b189 b21 b124 b20 b476 b173 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b276 : ¬ v 276 := u2x0 h.g15.c1295 (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b347 : ¬ v 347 := u12x0 (d13460 v h) b276 b63 b279 b9 b280 b33 b444 b443 b21 b173 (neg2 b69)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d13462 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 37 ∨ v 35 ∨ v 34 ∨ v 444 ∨ v 443 ∨ v 21 ∨ ¬ v 102 ∨ v 19 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  exact u12x12 (d11763 v h) (neg2 b612) (neg2 b287) b550 b21 b35 b34 b521 b517 (neg2 b5) (neg2 b2) (neg2 b86) b19

theorem d13463 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 27 ∨ v 7 ∨ ¬ v 208 ∨ ¬ v 29 ∨ ¬ v 378 ∨ v 8 ∨ v 189 ∨ v 21 ∨ ¬ v 102 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b34 : ¬ v 34 := u13x0 (d13461 v h) b123 b7 (neg2 b94) (neg2 b29) (neg2 b378) b189 b21 (neg2 b102) b20 b476 b173 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b61 : ¬ v 61 := u9x0 (d5918 v h) b444 (neg2 b86) b339 b291 b292 b340 b443 b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b475 : ¬ v 475 := u3x0 h.g27.c2420 (neg2 b377) b27
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b544 : v 544 := u10x2 (d13378 v h) b475 (neg2 b378) b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b347 : ¬ v 347 := u12x0 (d13462 v h) b37 b35 b34 b444 b443 b21 (neg2 b102) b19 (neg2 b5) (neg2 b86) (neg2 b2)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d13464 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 33 ∨ v 34 ∨ v 444 ∨ v 443 ∨ v 547 ∨ v 21 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 86 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d13465 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 518 ∨ v 514 ∨ v 33 ∨ v 34 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inl z))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13466 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b26 : v 26 := u3x2 h.g27.c2419 (neg2 b475) (neg2 b376)
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d13467 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 30 ∨ v 34 ∨ ¬ v 102 ∨ v 193 ∨ ¬ v 29 ∨ ¬ v 377 ∨ ¬ v 75 ∨ v 63 ∨ v 79 ∨ v 444 ∨ v 443 ∨ v 21 ∨ v 19 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b347 : ¬ v 347 := u12x0 (d13462 v h) b37 b35 b34 b444 b443 b21 (neg2 b102) b19 (neg2 b5) (neg2 b86) (neg2 b2)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d13468 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 34 ∨ v 63 ∨ v 444 ∨ v 443 ∨ v 547 ∨ v 21 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 86 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b347 : ¬ v 347 := u12x0 (d13464 v h) b33 b34 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  exact u8x8 (d13465 v h) b63 b518 b514 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d13469 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b34 : ¬ v 34 := u13x0 (d13461 v h) b123 b7 (neg2 b94) (neg2 b29) (neg2 b378) b189 b21 (neg2 b102) b20 b476 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b30 : ¬ v 30 := u18x1 (d13467 v h) b35 b34 (neg2 b102) b193 (neg2 b29) (neg2 b377) (neg2 b75) b63 b79 b444 b443 b21 b19 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b376)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  exact u2x2 h.g8.c681 (neg2 b119) b98

theorem d13470 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b243 : v 243 := u9x0 (d13469 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b603 : ¬ v 603 := u3x0 h.g38.c3349 (neg2 b378) b20
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b189 : v 189 := u13x6 (d13461 v h) (neg2 b34) b123 b7 (neg2 b94) (neg2 b29) (neg2 b378) b21 (neg2 b102) b20 b476 b173 (neg2 b69)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b100 : v 100 := u2x1 h.g11.c957 (neg2 b189)
  have b445 : ¬ v 445 := u14x0 (d13456 v h) b288 b63 b291 b292 b33 b21 b89 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b5) (neg2 b2)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b604 : ¬ v 604 := u3x0 h.g38.c3360 (neg2 b64) b22
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u6x6 (d10258 v h) (neg2 b293) b20 (neg2 b100) b604 b603 b606

theorem d13471 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 81 ∨ v 35 ∨ ¬ v 95 ∨ v 193 ∨ ¬ v 94 ∨ ¬ v 29 ∨ v 508 ∨ v 336 ∨ v 288 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 79 ∨ v 444 ∨ v 443 ∨ v 21 ∨ v 476 ∨ v 475 ∨ v 507 ∨ v 583 ∨ v 19 ∨ v 242 ∨ ¬ v 86 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b509 : v 509 := u13x0 (d13392 v h) b27 b583 b444 b443 b35 b507 b475 b508 b584 b476 (neg2 b29) (neg2 b95)
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  exact u7x7 (d10534 v h) (neg2 b299) (neg2 b81) b37 b241 b614 b242 b586

theorem d13472 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 9 ∨ v 584 ∨ v 35 ∨ ¬ v 95 ∨ ¬ v 29 ∨ v 508 ∨ ¬ v 379 ∨ v 444 ∨ v 7 ∨ v 443 ∨ v 21 ∨ v 476 ∨ v 475 ∨ v 507 ∨ v 583 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u7x2 (d12746 v h) b9 (neg2 b379) b7 b1 (neg2 b347) (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d13473 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b243 : v 243 := u9x0 (d13469 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b102 : ¬ v 102 := u10x0 (d13470 v h) (neg2 b34) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b27 : v 27 := u24x0 (d13471 v h) (neg2 b81) b35 (neg2 b95) b193 (neg2 b94) (neg2 b29) b508 b336 b288 (neg2 b75) (neg2 b74) b79 b444 b443 b21 b476 b475 b507 b583 b19 b242 (neg2 b86) b241
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b347 : ¬ v 347 := u18x0 (d13472 v h) b9 b584 b35 (neg2 b95) (neg2 b29) b508 (neg2 b379) b444 b7 b443 b21 b476 b475 b507 b583 b1 (neg2 b84)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d13474 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 102 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b243 : v 243 := u9x0 (d13469 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b34 : ¬ v 34 := u9x0 (d13473 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u5x0 (d11656 v h) b20 (neg2 b75) (neg2 b95) b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b81 : ¬ v 81 := u24x1 (d13471 v h) b27 b35 (neg2 b95) b193 (neg2 b94) (neg2 b29) b508 b336 b288 (neg2 b75) (neg2 b74) b79 b444 b443 b21 b476 b475 b507 b583 b19 b242 (neg2 b86) b241
  have b189 : v 189 := u14x7 (d13463 v h) b35 b27 b7 (neg2 b208) (neg2 b29) (neg2 b378) b8 b21 (neg2 b102) b20 b476 b173 (neg2 b69)
  have b100 : v 100 := u2x1 h.g11.c957 (neg2 b189)
  have b101 : ¬ v 101 := u2x1 h.g11.c958 (neg2 b189)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b80 : v 80 := u6x0 (d9856 v h) (neg2 b57) b7 b213 b212 b214
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d13475 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : v 243 := u9x0 (d13469 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u5x0 (d11656 v h) b20 (neg2 b75) (neg2 b95) b206
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b34 : ¬ v 34 := u9x0 (d13473 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b544 : v 544 := u10x2 (d13378 v h) b475 (neg2 b378) b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b30 : ¬ v 30 := u18x1 (d13467 v h) b35 b34 (neg2 b102) b193 (neg2 b29) (neg2 b377) (neg2 b75) b63 b79 b444 b443 b21 b19 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b376)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b27 : v 27 := u10x0 (d13474 v h) (neg2 b102) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b154 : v 154 := u6x2 (d9817 v h) b78 (neg2 b74) b153 b152 b26
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b66 : ¬ v 66 := u3x1 h.g31.c2685 (neg2 b540) b15
  have b596 : ¬ v 596 := u2x0 h.g37.c3271 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b297 : v 297 := u11x4 (d13132 v h) b596 (neg2 b98) b1 b373 b475 (neg2 b378) b476 b7 b294 (neg2 b84)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b28 : v 28 := u3x2 h.g16.c1458 (neg2 b297) (neg2 b94)
  exact u4x4 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36) (neg2 b40)

end Cached8101.AsymSevenEight
