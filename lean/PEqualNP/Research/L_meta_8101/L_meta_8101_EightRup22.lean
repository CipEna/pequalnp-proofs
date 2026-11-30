import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup21

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14640 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ ¬ v 58 ∨ v 66 ∨ ¬ v 3 ∨ v 114 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 375 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b339 : ¬ v 339 := u7x0 (d14639 v h) (neg2 b267) (neg2 b21) (neg2 b37) b76 b74 b73
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b153 : ¬ v 153 := u3x1 h.g51.c7068 (neg2 b338) b17
  have b18 : v 18 := u3x2 h.g51.c7069 (neg2 b338) (neg2 b158)
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b35 : v 35 := u7x0 (d10702 v h) b113 b375 b373 (neg2 b107) b114 (neg2 b199)
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b163 : ¬ v 163 := u3x1 h.g51.c7070 (neg2 b338) b19
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b49 : v 49 := u4x1 (d8000 v h) (neg2 b225) b163 b17
  have b15 : v 15 := u5x0 h.g44.c6129 b40 b153 b189 b64
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b2 : ¬ v 2 := u4x0 h.g0.c41 (neg2 b15) (neg2 b18) (neg2 b24)
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b67 : ¬ v 67 := u6x3 (d14628 v h) b2 (neg2 b21) b6 b265 (neg2 b225)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14641 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 266 ∨ ¬ v 21 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b338 : v 338 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b19 : v 19 := u3x2 h.g51.c7070 (neg2 b338) (neg2 b163)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  exact u5x5 h.g16.c1930 b35 b73 b74 b39 b76

theorem d14642 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 339 ∨ ¬ v 163 ∨ ¬ v 21 ∨ v 114 ∨ ¬ v 37 ∨ ¬ v 107 ∨ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  exact u7x7 (d10702 v h) b35 b113 b375 b373 (neg2 b107) b114 (neg2 b199)

theorem d14643 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 339 ∨ v 153 ∨ ¬ v 266 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 66 ∨ ¬ v 3 ∨ ¬ v 84 ∨ v 68 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 375 ∨ v 73 ∨ v 332 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b5 : v 5 := u4x2 (d8469 v h) (neg2 b163) b35 (neg2 b19)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b24 : v 24 := u3x2 h.g51.c7082 (neg2 b339) (neg2 b220)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b331 : ¬ v 331 := u3x0 h.g51.c7016 (neg2 b220) b15
  have b64 : v 64 := u5x4 h.g44.c6132 b15 b40 b153 (neg2 b220)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b18 : ¬ v 18 := u4x0 h.g5.c489 (neg2 b24) (neg2 b58) (neg2 b64)
  have b59 : ¬ v 59 := u4x2 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b64)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b230 : v 230 := u5x4 h.g44.c6211 b16 b40 b158 (neg2 b220)
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  exact u5x5 h.g35.c4520 b18 b34 b42 b199 (neg2 b230)

theorem d14644 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 67 ∨ v 18 ∨ v 158 ∨ v 194 ∨ v 34 ∨ v 40 ∨ ¬ v 24 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 66 ∨ ¬ v 3 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b230 : v 230 := u5x4 h.g44.c6208 b16 b40 b158 b194
  exact u5x5 h.g35.c4520 b18 b34 b42 b199 (neg2 b230)

theorem d14645 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 158 ∨ v 194 ∨ v 40 ∨ ¬ v 24 ∨ ¬ v 220 ∨ ¬ v 41 ∨ v 189 ∨ v 153 ∨ v 66 ∨ ¬ v 3 ∨ v 114 ∨ ¬ v 107 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b16 : v 16 := u5x0 h.g44.c6210 b40 b158 b194 b64
  have b15 : v 15 := u5x0 h.g44.c6129 b40 b153 b189 b64
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b32 : v 32 := u5x0 h.g45.c6393 b40 b48 (neg2 b220) b64
  have b26 : ¬ v 26 := u4x2 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b32)
  have b78 : v 78 := u9x1 (d7567 v h) (neg2 b75) b66 b114 b25 b17 (neg2 b32) (neg2 b24) b1
  exact u3x3 (d12742 v h) b26 b101 (neg2 b78)

theorem d14646 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 194 ∨ v 34 ∨ v 40 ∨ ¬ v 24 ∨ v 330 ∨ ¬ v 220 ∨ ¬ v 41 ∨ v 199 ∨ v 189 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 66 ∨ ¬ v 3 ∨ v 114 ∨ ¬ v 107 ∨ v 17 ∨ v 332 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b64 : v 64 := u14x0 (d14645 v h) b158 b194 b40 (neg2 b24) (neg2 b220) (neg2 b41) b189 b153 b66 (neg2 b3) b114 (neg2 b107) b17
  have b15 : ¬ v 15 := u4x1 h.g2.c181 (neg2 b2) (neg2 b58) (neg2 b64)
  have b331 : ¬ v 331 := u3x0 h.g51.c7016 (neg2 b220) b15
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b18 : ¬ v 18 := u4x0 h.g5.c489 (neg2 b24) (neg2 b58) (neg2 b64)
  exact u15x15 (d14644 v h) (neg2 b64) b67 b18 b158 b194 b34 b40 (neg2 b24) (neg2 b41) b199 (neg2 b21) (neg2 b58) b66 (neg2 b3) b68

theorem d14647 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 40 ∨ ¬ v 24 ∨ v 330 ∨ ¬ v 374 ∨ v 35 ∨ ¬ v 41 ∨ v 199 ∨ v 189 ∨ ¬ v 216 ∨ ¬ v 266 ∨ ¬ v 222 ∨ v 114 ∨ v 76 ∨ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b3 : v 3 := u2x0 (d12925 v h) (neg2 b222)
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b158 : v 158 := u19x0 (d14646 v h) b194 b34 b40 (neg2 b24) b330 (neg2 b220) (neg2 b41) b199 b189 b153 (neg2 b21) (neg2 b58) b66 (neg2 b3) b114 (neg2 b107) b17 b332
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b15 : v 15 := u5x0 h.g44.c6129 b40 b153 b189 b64
  have b2 : ¬ v 2 := u4x0 h.g0.c41 (neg2 b15) (neg2 b18) (neg2 b24)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b6 : v 6 := u5x0 h.g37.c4754 b35 (neg2 b163) b194 b230
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b25 : ¬ v 25 := u7x6 (d12203 v h) (neg2 b41) (neg2 b3) b76 b74 (neg2 b6) b73
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b48 : ¬ v 48 := u4x3 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b47)
  have b32 : ¬ v 32 := u9x6 (d7567 v h) (neg2 b75) b78 b66 b114 b25 b17 (neg2 b24) b1
  exact u5x5 h.g45.c6393 b32 b40 b48 (neg2 b220) b64

theorem d14648 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 41 ∨ ¬ v 222 ∨ v 114 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 375 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b3 : v 3 := u2x0 (d12925 v h) (neg2 b222)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b266 : v 266 := u11x0 (d14640 v h) (neg2 b58) b66 (neg2 b3) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b338 : ¬ v 338 := u7x0 (d14641 v h) (neg2 b266) (neg2 b21) (neg2 b37) b76 b74 b73
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b199 : ¬ v 199 := u8x0 (d14642 v h) (neg2 b339) (neg2 b163) (neg2 b21) b114 (neg2 b37) (neg2 b107) b375
  have b189 : ¬ v 189 := u3x1 h.g51.c7076 (neg2 b339) b17
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b24 : v 24 := u3x2 h.g51.c7082 (neg2 b339) (neg2 b220)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b34 : v 34 := u17x0 (d14647 v h) b40 (neg2 b24) b330 (neg2 b374) b35 (neg2 b41) b199 b189 (neg2 b216) (neg2 b266) (neg2 b222) b114 b76 b74 b17 (neg2 b225)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b194 : ¬ v 194 := u3x1 h.g51.c7077 (neg2 b339) b18
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b57 : v 57 := u5x0 h.g20.c2797 b61 b66 b63 b68
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b235 : ¬ v 235 := u5x4 h.g37.c4755 b6 b35 (neg2 b163) b194
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d14649 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 266 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  exact u5x5 h.g9.c873 b5 b73 b74 b13 b76

theorem d14650 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 274 ∨ ¬ v 5 ∨ ¬ v 63 ∨ v 194 ∨ v 158 ∨ v 233 ∨ ¬ v 41 ∨ ¬ v 216 ∨ ¬ v 266 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 116 ∨ ¬ v 37 ∨ ¬ v 70 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b16 : v 16 := u5x0 h.g44.c6210 b40 b158 b194 b64
  have b6 : ¬ v 6 := u4x2 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b16)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b57 : ¬ v 57 := u4x2 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b63)
  have b23 : ¬ v 23 := u4x2 h.g2.c224 (neg2 b14) (neg2 b16) (neg2 b24)
  have b235 : v 235 := u5x4 h.g43.c5931 b23 b127 b47 (neg2 b216)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d14651 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 194 ∨ v 158 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 58 ∨ v 66 ∨ ¬ v 3 ∨ v 114 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 375 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b266 : v 266 := u11x0 (d14640 v h) (neg2 b58) b66 (neg2 b3) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b34 : ¬ v 34 := u9x0 (d14649 v h) (neg2 b35) (neg2 b266) (neg2 b21) (neg2 b58) (neg2 b37) b76 b74 b73
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b338 : ¬ v 338 := u7x0 (d14641 v h) (neg2 b266) (neg2 b21) (neg2 b37) b76 b74 b73
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b199 : ¬ v 199 := u8x0 (d14642 v h) (neg2 b339) (neg2 b163) (neg2 b21) b114 (neg2 b37) (neg2 b107) b375
  have b19 : ¬ v 19 := u18x0 (d14643 v h) (neg2 b41) b199 (neg2 b339) b153 (neg2 b266) (neg2 b21) (neg2 b58) b66 (neg2 b3) (neg2 b84) b68 (neg2 b37) b76 b74 b375 b73 b332
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b189 : ¬ v 189 := u3x1 h.g51.c7076 (neg2 b339) b17
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b330 : ¬ v 330 := u3x0 h.g51.c7006 (neg2 b172) b9
  have b184 : ¬ v 184 := u18x0 (d14650 v h) (neg2 b274) (neg2 b5) (neg2 b63) b194 b158 b233 (neg2 b41) (neg2 b216) (neg2 b266) (neg2 b21) (neg2 b58) (neg2 b3) (neg2 b116) (neg2 b37) (neg2 b70) b76 b73
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b24 : v 24 := u3x2 h.g51.c7082 (neg2 b339) (neg2 b220)
  have b40 : v 40 := u19x3 (d14646 v h) b158 b194 b34 (neg2 b24) b330 (neg2 b220) (neg2 b41) b199 b189 b153 (neg2 b21) (neg2 b58) b66 (neg2 b3) b114 (neg2 b107) b17 b332
  exact u4x4 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d14652 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 35 ∨ ¬ v 41 ∨ v 66 ∨ ¬ v 3 ∨ v 68 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2797 b61 b66 b63 b68
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d14653 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 58 ∨ v 66 ∨ ¬ v 3 ∨ v 114 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 375 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b63 : v 63 := u10x0 (d14652 v h) (neg2 b35) (neg2 b41) b66 (neg2 b3) b68 (neg2 b37) b76 b74 b73
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b266 : v 266 := u11x0 (d14640 v h) (neg2 b58) b66 (neg2 b3) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b34 : ¬ v 34 := u9x0 (d14649 v h) (neg2 b35) (neg2 b266) (neg2 b21) (neg2 b58) (neg2 b37) b76 b74 b73
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b338 : ¬ v 338 := u7x0 (d14641 v h) (neg2 b266) (neg2 b21) (neg2 b37) b76 b74 b73
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b194 : v 194 := u15x1 (d14651 v h) (neg2 b63) b158 (neg2 b35) (neg2 b41) (neg2 b58) b66 (neg2 b3) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b18 : v 18 := u3x2 h.g51.c7077 (neg2 b339) (neg2 b194)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b373 : v 373 := u4x1 h.g55.c7381 (neg2 b84) b374 b375
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d14654 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 37 ∨ v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b3 : v 3 := u2x0 (d12925 v h) (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b266 : v 266 := u11x0 (d14640 v h) (neg2 b58) b66 (neg2 b3) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b338 : ¬ v 338 := u7x0 (d14641 v h) (neg2 b266) (neg2 b21) (neg2 b37) b76 b74 b73
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b189 : ¬ v 189 := u3x1 h.g51.c7076 (neg2 b339) b17
  have b199 : ¬ v 199 := u8x0 (d14642 v h) (neg2 b339) (neg2 b163) (neg2 b21) b114 (neg2 b37) (neg2 b107) b375
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b35 : v 35 := u10x0 (d14648 v h) (neg2 b41) (neg2 b222) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b34 : ¬ v 34 := u9x0 (d14649 v h) (neg2 b35) (neg2 b266) (neg2 b21) (neg2 b58) (neg2 b37) b76 b74 b73
  have b63 : v 63 := u10x0 (d14652 v h) (neg2 b35) (neg2 b41) b66 (neg2 b3) b68 (neg2 b37) b76 b74 b73
  have b158 : v 158 := u13x0 (d14653 v h) (neg2 b35) (neg2 b41) (neg2 b58) b66 (neg2 b3) b114 (neg2 b37) b76 b74 b375 b17 (neg2 b225)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b39 : v 39 := u3x2 h.g55.c7372 (neg2 b374) (neg2 b216)
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b24 : v 24 := u3x2 h.g51.c7082 (neg2 b339) (neg2 b220)
  have b59 : ¬ v 59 := u4x2 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b63)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b15 : v 15 := u5x0 h.g44.c6129 b40 b153 b189 b64
  have b328 : ¬ v 328 := u3x0 h.g50.c6991 (neg2 b220) b64
  have b2 : ¬ v 2 := u4x0 h.g0.c41 (neg2 b15) (neg2 b18) (neg2 b24)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b6 : v 6 := u5x0 h.g36.c4702 b122 (neg2 b163) b194 b59
  have b14 : ¬ v 14 := u7x3 (d12478 v h) (neg2 b57) (neg2 b3) b73 b76 (neg2 b6) b74
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d14655 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 340 ∨ v 337 ∨ v 265 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  exact u7x7 (d14639 v h) (neg2 b339) (neg2 b267) (neg2 b21) (neg2 b37) b76 b74 b73

theorem d14657 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b114 : v 114 := u6x0 (d14654 v h) (neg2 b37) b74 b33 b17 (neg2 b225)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b66 : ¬ v 66 := u2x0 (d12946 v h) (neg2 b114)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b274 : ¬ v 274 := u7x1 (d14638 v h) (neg2 b82) (neg2 b37) b74 b33 b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b158 : ¬ v 158 := u10x0 (d14655 v h) b18 (neg2 b21) (neg2 b37) b76 b74 b340 b337 b265 b73
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b338 : ¬ v 338 := u7x0 (d14641 v h) (neg2 b266) (neg2 b21) (neg2 b37) b76 b74 b73
  have b4 : v 4 := u3x2 h.g23.c3236 (neg2 b119) (neg2 b70)
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b35 : v 35 := u5x0 h.g16.c1939 b73 (neg2 b82) b39 b76
  have b6 : v 6 := u5x0 h.g10.c1117 b73 b74 b14 b76
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d14658 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 163 ∨ ¬ v 39 ∨ ¬ v 84 ∨ ¬ v 58 ∨ ¬ v 5 ∨ v 37 ∨ v 76 ∨ v 74 ∨ v 375 ∨ v 73 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b35 : ¬ v 35 := u4x1 h.g8.c680 (neg2 b34) (neg2 b58) (neg2 b59)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : ¬ v 208 := u3x1 h.g55.c7370 (neg2 b374) b37
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d14659 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 163 ∨ v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b37 : ¬ v 37 := u5x0 (d14657 v h) b74 b33 b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : v 67 := u6x0 (d14620 v h) b115 (neg2 b225) b33 b37 b223
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b224 : ¬ v 224 := u6x1 (d14636 v h) b37 (neg2 b67) b33 b17 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b34 : ¬ v 34 := u12x0 (d14658 v h) (neg2 b163) (neg2 b39) (neg2 b84) (neg2 b58) (neg2 b5) b37 b76 b74 b375 b73 (neg2 b225)
  have b3 : v 3 := u2x0 (d12925 v h) (neg2 b222)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b199 : ¬ v 199 := u7x6 (d10702 v h) b35 b113 b375 b373 (neg2 b107) b114
  have b208 : ¬ v 208 := u3x1 h.g55.c7370 (neg2 b374) b37
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b6 : v 6 := u5x0 h.g37.c4756 b35 (neg2 b163) b194 b59
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b25 : ¬ v 25 := u9x8 (d11932 v h) b17 b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u5x5 h.g11.c1207 b8 b77 (neg2 b70) b14 b80

theorem d14660 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 59 ∨ ¬ v 2 ∨ v 13 ∨ ¬ v 266 ∨ ¬ v 84 ∨ ¬ v 58 ∨ ¬ v 94 ∨ ¬ v 67 ∨ v 12 ∨ v 37 ∨ ¬ v 75 ∨ v 375 ∨ v 340 ∨ v 337 ∨ v 265 ∨ v 332 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b373 : ¬ v 373 := u3x0 h.g55.c7362 (neg2 b172) b37
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b15 : v 15 := u3x2 h.g51.c7016 (neg2 b331) (neg2 b220)
  have b24 : v 24 := u3x2 h.g51.c7082 (neg2 b339) (neg2 b220)
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b328 : ¬ v 328 := u3x0 h.g50.c6991 (neg2 b220) b64
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : ¬ v 261 := u6x2 (d12827 v h) b328 b12 b265 b59 (neg2 b94)
  exact u2x2 (d12718 v h) b261 b158

theorem d14661 (v : Nat → Prop) (h : Inputs v) : v 216 ∨ ¬ v 35 ∨ ¬ v 266 ∨ ¬ v 39 ∨ ¬ v 67 ∨ ¬ v 75 ∨ v 340 ∨ v 337 ∨ v 332 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : ¬ v 216 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b330 : v 330 := u5x2 h.g51.c7025 (neg2 b67) b329 b331 b332
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b180 : v 180 := u2x1 h.g50.c7001 (neg2 b330)
  have b19 : v 19 := u3x2 h.g51.c7070 (neg2 b338) (neg2 b163)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  exact u4x4 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d14662 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b37 : ¬ v 37 := u5x0 (d14657 v h) b74 b33 b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : v 67 := u6x0 (d14620 v h) b115 (neg2 b225) b33 b37 b223
  have b224 : ¬ v 224 := u6x1 (d14636 v h) b37 (neg2 b67) b33 b17 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b12 : ¬ v 12 := u6x0 (d14627 v h) b74 b33 b37 b17 (neg2 b225)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : v 35 := u6x0 (d14659 v h) (neg2 b163) b74 b33 b17 (neg2 b225)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b216 : v 216 := u9x0 (d14661 v h) (neg2 b35) (neg2 b266) (neg2 b39) (neg2 b67) (neg2 b75) b340 b337 b332
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b59 : v 59 := u17x1 (d14660 v h) (neg2 b274) (neg2 b2) b13 (neg2 b266) (neg2 b84) (neg2 b58) (neg2 b94) (neg2 b67) b12 b37 (neg2 b75) b375 b340 b337 b265 b332
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d14663 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 13 ∨ v 261 ∨ ¬ v 199 ∨ ¬ v 84 ∨ ¬ v 5 ∨ ¬ v 67 ∨ v 37 ∨ ¬ v 75 ∨ v 375 ∨ v 340 ∨ v 337 ∨ v 332 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b330 : ¬ v 330 := u3x0 (d12740 v h) (neg2 b274) b261
  have b373 : ¬ v 373 := u3x0 h.g55.c7362 (neg2 b172) b37
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b24 : v 24 := u3x2 h.g51.c7082 (neg2 b339) (neg2 b220)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b15 : v 15 := u3x2 h.g51.c7016 (neg2 b331) (neg2 b220)
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d14664 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u5x0 (d14662 v h) b74 b33 b17 (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b37 : ¬ v 37 := u5x0 (d14657 v h) b74 b33 b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : v 67 := u6x0 (d14620 v h) b115 (neg2 b225) b33 b37 b223
  have b224 : ¬ v 224 := u6x1 (d14636 v h) b37 (neg2 b67) b33 b17 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b274 : ¬ v 274 := u13x0 (d14663 v h) b13 b261 (neg2 b199) (neg2 b84) (neg2 b5) (neg2 b67) b37 (neg2 b75) b375 b340 b337 b332
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b34 : v 34 := u7x0 (d14630 v h) (neg2 b158) b346 b318 b374 b33 (neg2 b225)
  have b330 : v 330 := u5x2 h.g51.c7025 (neg2 b67) b329 b331 b332
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  exact u2x2 (d12938 v h) b2 (neg2 b330)

theorem d14665 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b37 : ¬ v 37 := u5x0 (d14657 v h) b74 b33 b17 (neg2 b225)
  have b67 : v 67 := u6x0 (d14620 v h) b115 (neg2 b225) b33 b37 b223
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b224 : ¬ v 224 := u6x1 (d14636 v h) b37 (neg2 b67) b33 b17 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b266 : ¬ v 266 := u5x0 (d14662 v h) b74 b33 b17 (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b35 : ¬ v 35 := u5x0 (d14664 v h) b74 b33 b17 (neg2 b225)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b373 : v 373 := u7x3 (d10702 v h) b35 b113 b375 (neg2 b107) b114 (neg2 b199)
  have b34 : v 34 := u7x0 (d14630 v h) (neg2 b158) b346 b318 b374 b33 (neg2 b225)
  have b172 : ¬ v 172 := u3x1 h.g55.c7362 (neg2 b373) b37
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  have b9 : v 9 := u3x2 h.g51.c7014 (neg2 b331) (neg2 b208)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21) (neg2 b23)

theorem d14666 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  exact u6x6 (d14633 v h) (neg2 b74) b115 b223 b33 b17 (neg2 b225)

theorem d14667 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 35 ∨ v 223 ∨ v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b38 : v 38 := u5x2 h.g15.c1837 b33 b37 (neg2 b83) b68
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b163 : ¬ v 163 := u7x6 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225)
  have b345 : v 345 := u4x1 h.g52.c7149 (neg2 b83) b346 b347
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u7x0 (d14630 v h) (neg2 b158) b346 b318 b374 b33 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b303 : ¬ v 303 := u2x0 h.g48.c6777 b212
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b302 : v 302 := u5x2 h.g48.c6793 (neg2 b66) b301 b303 b304
  have b18 : v 18 := u3x2 h.g49.c6837 (neg2 b310) (neg2 b158)
  have b23 : v 23 := u3x2 h.g49.c6841 (neg2 b310) (neg2 b180)
  have b13 : v 13 := u3x2 h.g48.c6775 (neg2 b302) (neg2 b180)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d14669 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 13 ∨ ¬ v 216 ∨ ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 74 ∨ v 312 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6849 (neg2 b216) b23
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d14670 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 266 ∨ ¬ v 163 ∨ ¬ v 274 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b11 : v 11 := u3x2 h.g46.c6542 (neg2 b274) (neg2 b176)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d14671 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 311 ∨ v 293 ∨ v 279 ∨ ¬ v 266 ∨ ¬ v 216 ∨ ¬ v 163 ∨ v 189 ∨ ¬ v 172 ∨ v 153 ∨ v 161 ∨ ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 66 ∨ ¬ v 96 ∨ ¬ v 83 ∨ v 37 ∨ ¬ v 74 ∨ v 312 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b23 : v 23 := u3x2 h.g49.c6849 (neg2 b311) (neg2 b216)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b18 : ¬ v 18 := u9x0 (d14669 v h) (neg2 b13) (neg2 b216) (neg2 b163) (neg2 b2) (neg2 b5) (neg2 b74) b312 b309
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b9 : ¬ v 9 := u4x0 h.g0.c52 (neg2 b13) (neg2 b21) (neg2 b23)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b61 : v 61 := u5x4 h.g40.c5163 b9 b37 (neg2 b172) b189
  have b244 : ¬ v 244 := u5x4 h.g39.c5153 b9 b37 b153 b189
  have b169 : ¬ v 169 := u3x0 h.g26.c3558 (neg2 b66) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b63 : ¬ v 63 := u4x3 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b61)
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b294 : ¬ v 294 := u2x0 h.g47.c6702 b244
  have b171 : v 171 := u4x3 h.g27.c3581 (neg2 b172) b169 b170
  have b215 : ¬ v 215 := u3x0 h.g30.c3862 (neg2 b96) b63
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b6 : v 6 := u3x2 h.g46.c6573 (neg2 b278) (neg2 b163)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b39 : v 39 := u5x1 h.g43.c5885 b14 b158 b194 b63
  have b59 : v 59 := u3x2 h.g26.c3522 (neg2 b162) (neg2 b96)
  have b214 : v 214 := u4x2 h.g30.c3863 (neg2 b216) b213 b215
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b70 : ¬ v 70 := u3x1 h.g30.c3849 (neg2 b214) b14
  have b72 : ¬ v 72 := u3x1 h.g27.c3575 (neg2 b171) b10
  exact u5x5 h.g16.c1900 b34 b37 b70 (neg2 b83) b72

theorem d14672 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 223 ∨ v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  have b5 : v 5 := u4x3 (d7880 v h) b76 b75 (neg2 b66)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b275 : ¬ v 275 := u7x0 (d14667 v h) b35 b223 b37 b33 b17 (neg2 b225)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b153 : ¬ v 153 := u4x1 (d8590 v h) b1 b276 b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b373 : ¬ v 373 := u3x0 h.g55.c7362 (neg2 b172) b37
  have b345 : ¬ v 345 := u3x0 h.g52.c7130 (neg2 b172) b37
  have b317 : ¬ v 317 := u3x0 h.g49.c6898 (neg2 b172) b37
  have b199 : ¬ v 199 := u7x0 (d14598 v h) b317 b345 b373 b35 b33 (neg2 b225)
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b163 : v 163 := u5x2 h.g34.c4258 b17 b33 b199 (neg2 b225)
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b208 : ¬ v 208 := u3x1 h.g52.c7138 (neg2 b346) b37
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b293 : ¬ v 293 := u2x0 h.g47.c6694 b208
  have b310 : ¬ v 310 := u5x0 (d14670 v h) (neg2 b266) (neg2 b163) (neg2 b274) (neg2 b5)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b13 : ¬ v 13 := u20x0 (d14671 v h) (neg2 b311) b293 b279 (neg2 b266) (neg2 b216) (neg2 b163) b189 (neg2 b172) b153 b161 (neg2 b5) (neg2 b21) (neg2 b66) (neg2 b96) (neg2 b83) b37 (neg2 b74) b312 b309
  have b303 : ¬ v 303 := u3x0 h.g48.c6783 (neg2 b216) b13
  have b302 : v 302 := u5x2 h.g48.c6793 (neg2 b66) b301 b303 b304
  have b176 : v 176 := u2x1 h.g48.c6769 (neg2 b302)
  have b9 : v 9 := u3x2 h.g48.c6774 (neg2 b302) (neg2 b172)
  have b11 : v 11 := u3x2 h.g46.c6542 (neg2 b274) (neg2 b176)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  exact u4x4 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21) (neg2 b22)

theorem d14673 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 266 ∨ v 223 ∨ v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  have b5 : v 5 := u4x3 (d7880 v h) b76 b75 (neg2 b66)
  have b35 : v 35 := u6x0 (d14672 v h) b223 b37 b33 b17 (neg2 b225)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b38 : v 38 := u5x2 h.g15.c1837 b33 b37 (neg2 b83) b68
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b176 : ¬ v 176 := u3x1 h.g46.c6542 (neg2 b274) b11
  have b345 : ¬ v 345 := u3x0 h.g52.c7130 (neg2 b172) b37
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b303 : v 303 := u5x3 h.g48.c6793 (neg2 b66) b301 b302 b304
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b208 : ¬ v 208 := u3x1 h.g52.c7138 (neg2 b346) b37
  have b194 : ¬ v 194 := u3x1 h.g52.c7135 (neg2 b346) b34
  have b13 : v 13 := u3x2 h.g48.c6783 (neg2 b303) (neg2 b216)
  have b23 : v 23 := u3x2 h.g49.c6849 (neg2 b311) (neg2 b216)
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b18 : ¬ v 18 := u9x0 (d14669 v h) (neg2 b13) (neg2 b216) (neg2 b163) (neg2 b2) (neg2 b5) (neg2 b74) b312 b309
  have b9 : ¬ v 9 := u4x0 h.g0.c52 (neg2 b13) (neg2 b21) (neg2 b23)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b61 : v 61 := u5x4 h.g40.c5163 b9 b37 (neg2 b172) b189
  have b244 : ¬ v 244 := u5x4 h.g39.c5153 b9 b37 b153 b189
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b63 : ¬ v 63 := u4x3 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b61)
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b14 : v 14 := u5x0 h.g43.c5885 b39 b158 b194 b63
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  exact u3x3 h.g46.c6573 (neg2 b278) (neg2 b163) b6

theorem d14674 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 223 ∨ v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b35 : v 35 := u6x0 (d14672 v h) b223 b37 b33 b17 (neg2 b225)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b38 : v 38 := u5x2 h.g15.c1837 b33 b37 (neg2 b83) b68
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b311 : ¬ v 311 := u7x0 (d14673 v h) (neg2 b266) b223 b37 b33 b17 (neg2 b225)
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d14675 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  have b38 : v 38 := u5x2 h.g15.c1837 b33 b37 (neg2 b83) b68
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b5 : v 5 := u4x3 (d7880 v h) b76 b75 (neg2 b66)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b35 : v 35 := u6x0 (d14672 v h) b223 b37 b33 b17 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b266 : ¬ v 266 := u6x0 (d14674 v h) b223 b37 b33 b17 (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b208 : ¬ v 208 := u3x1 h.g52.c7138 (neg2 b346) b37
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b176 : ¬ v 176 := u3x1 h.g46.c6542 (neg2 b274) b11
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b303 : v 303 := u5x3 h.g48.c6793 (neg2 b66) b301 b302 b304
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b13 : v 13 := u3x2 h.g48.c6783 (neg2 b303) (neg2 b216)
  have b19 : v 19 := u3x2 h.g49.c6846 (neg2 b311) (neg2 b199)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d14676 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 267 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 84 ∨ v 37 ∨ v 375 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b19 : v 19 := u3x2 h.g49.c6846 (neg2 b311) (neg2 b199)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b373 : v 373 := u4x1 h.g55.c7381 (neg2 b84) b374 b375
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  exact u3x3 h.g55.c7362 (neg2 b373) (neg2 b172) b37

theorem d14677 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 61 ∨ v 153 ∨ ¬ v 310 ∨ v 261 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 21 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b18 : v 18 := u3x2 h.g49.c6837 (neg2 b310) (neg2 b158)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b24 : v 24 := u3x2 h.g49.c6842 (neg2 b310) (neg2 b184)
  have b40 : ¬ v 40 := u4x3 h.g3.c279 (neg2 b12) (neg2 b16) (neg2 b38)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b64 : ¬ v 64 := u4x3 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b61)
  exact u5x5 h.g44.c6129 b15 b40 b153 b189 b64

theorem d14678 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b223 : v 223 := u5x0 (d14675 v h) b37 b33 b17 (neg2 b225)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b38 : v 38 := u5x2 h.g15.c1834 b33 b37 b67 b68
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b311 : ¬ v 311 := u8x0 (d14676 v h) (neg2 b267) (neg2 b5) (neg2 b38) (neg2 b84) b37 b375 (neg2 b225)
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b153 : ¬ v 153 := u3x1 h.g49.c6836 (neg2 b310) b17
  have b18 : v 18 := u3x2 h.g49.c6837 (neg2 b310) (neg2 b158)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b61 : v 61 := u5x4 h.g39.c5154 b9 b37 b153 b189
  have b184 : ¬ v 184 := u9x0 (d14677 v h) (neg2 b61) b153 (neg2 b310) b261 b189 (neg2 b2) (neg2 b21) (neg2 b38)
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b208 : ¬ v 208 := u3x1 h.g55.c7370 (neg2 b374) b37
  have b35 : v 35 := u3x2 h.g55.c7368 (neg2 b374) (neg2 b199)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  exact u3x3 h.g46.c6542 (neg2 b274) (neg2 b176) b11

theorem d14679 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 266 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 84 ∨ v 37 ∨ v 375 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b274 : ¬ v 274 := u5x3 (d14670 v h) (neg2 b310) (neg2 b266) (neg2 b163) (neg2 b5)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  exact u4x4 h.g55.c7381 (neg2 b84) b373 b374 b375

theorem d14680 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 274 ∨ ¬ v 24 ∨ v 189 ∨ v 153 ∨ ¬ v 266 ∨ ¬ v 21 ∨ ¬ v 38 ∨ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b11 : v 11 := u3x2 h.g46.c6542 (neg2 b274) (neg2 b176)
  have b40 : ¬ v 40 := u4x3 h.g5.c419 (neg2 b22) (neg2 b24) (neg2 b38)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b15 : ¬ v 15 := u4x1 h.g0.c55 (neg2 b11) (neg2 b22) (neg2 b24)
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b61 : v 61 := u5x4 h.g39.c5154 b9 b37 b153 b189
  exact u4x4 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b61) (neg2 b64)

theorem d14681 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ ¬ v 266 ∨ ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 66 ∨ ¬ v 95 ∨ v 37 ∨ ¬ v 74 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b208 : ¬ v 208 := u3x1 h.g55.c7370 (neg2 b374) b37
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b176 : ¬ v 176 := u9x0 (d14680 v h) (neg2 b274) (neg2 b24) b189 b153 (neg2 b266) (neg2 b21) (neg2 b38) b37
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b303 : v 303 := u5x3 h.g48.c6793 (neg2 b66) b301 b302 b304
  have b13 : v 13 := u4x0 (d14612 v h) (neg2 b303) (neg2 b95) (neg2 b274)
  have b15 : v 15 := u3x2 h.g48.c6784 (neg2 b303) (neg2 b220)
  have b9 : ¬ v 9 := u4x0 h.g0.c53 (neg2 b15) (neg2 b21) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b244 : ¬ v 244 := u5x4 h.g39.c5153 b9 b37 b153 b189
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b216 : ¬ v 216 := u3x1 h.g49.c6849 (neg2 b311) b23
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b6 : v 6 := u3x2 h.g46.c6573 (neg2 b278) (neg2 b163)
  have b14 : v 14 := u3x2 h.g45.c6436 (neg2 b261) (neg2 b144)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d14682 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b223 : v 223 := u5x0 (d14675 v h) b37 b33 b17 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b38 : v 38 := u5x2 h.g15.c1834 b33 b37 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b266 : v 266 := u5x0 (d14678 v h) b37 b33 b17 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b310 : ¬ v 310 := u8x0 (d14679 v h) (neg2 b266) (neg2 b5) (neg2 b38) (neg2 b84) b37 b375 (neg2 b225)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b374 : ¬ v 374 := u13x0 (d14681 v h) b189 (neg2 b311) b153 (neg2 b266) (neg2 b5) (neg2 b21) (neg2 b38) (neg2 b66) (neg2 b95) b37 (neg2 b74) (neg2 b225)
  have b373 : v 373 := u4x1 h.g55.c7381 (neg2 b84) b374 b375
  have b172 : ¬ v 172 := u3x1 h.g55.c7362 (neg2 b373) b37
  have b35 : v 35 := u3x2 h.g55.c7360 (neg2 b373) (neg2 b163)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6550 (neg2 b275) (neg2 b212) b11

theorem d14683 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 95 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 24 ∨ ¬ v 373 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b158 : ¬ v 158 := u3x1 h.g55.c7359 (neg2 b373) b34
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b39 : ¬ v 39 := u4x3 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b38)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b180 : ¬ v 180 := u3x1 h.g55.c7364 (neg2 b373) b39
  have b216 : ¬ v 216 := u3x1 h.g49.c6849 (neg2 b311) b23
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  have b14 : v 14 := u3x2 h.g45.c6436 (neg2 b261) (neg2 b144)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g43.c5984 b23 b39 b47 b199 b63

theorem d14684 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 373 ∨ ¬ v 21 ∨ ¬ v 266 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b39 : v 39 := u3x2 h.g55.c7364 (neg2 b373) (neg2 b180)
  exact u4x4 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37) (neg2 b39)

theorem d14685 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 15 ∨ v 180 ∨ ¬ v 24 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 189 ∨ v 153 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b13 : ¬ v 13 := u4x0 h.g0.c56 (neg2 b15) (neg2 b23) (neg2 b24)
  have b252 : ¬ v 252 := u5x4 h.g42.c5803 b13 b39 b153 b189
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d14686 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 95 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 24 ∨ ¬ v 373 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 311 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b3 : ¬ v 3 := u12x1 (d14683 v h) (neg2 b13) (neg2 b2) (neg2 b15) (neg2 b95) (neg2 b41) b199 (neg2 b24) (neg2 b373) (neg2 b11) (neg2 b38) (neg2 b311)
  have b158 : ¬ v 158 := u3x1 h.g55.c7359 (neg2 b373) b34
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  exact u5x5 h.g33.c4177 b3 b33 b158 b194 (neg2 b225)

theorem d14687 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 19 ∨ ¬ v 373 ∨ v 283 ∨ v 339 ∨ v 367 ∨ ¬ v 21 ∨ v 267 ∨ ¬ v 37 ∨ v 284 ∨ v 368 ∨ v 340 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g55.c7359 (neg2 b373) (neg2 b158) b34

theorem d14688 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 95 ∨ ¬ v 2 ∨ v 180 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 24 ∨ ¬ v 373 ∨ ¬ v 275 ∨ ¬ v 38 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ ¬ v 37 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b23 : ¬ v 23 := u9x0 (d14685 v h) (neg2 b15) b180 (neg2 b24) (neg2 b21) (neg2 b275) b189 b153 (neg2 b37)
  have b13 : ¬ v 13 := u13x1 (d14686 v h) (neg2 b2) (neg2 b15) (neg2 b95) (neg2 b41) b199 (neg2 b24) (neg2 b373) (neg2 b11) (neg2 b38) (neg2 b311) b33 (neg2 b225)
  have b216 : ¬ v 216 := u3x1 h.g49.c6849 (neg2 b311) b23
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d14689 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 2 ∨ v 180 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 24 ∨ ¬ v 373 ∨ v 68 ∨ v 67 ∨ v 66 ∨ ¬ v 275 ∨ ¬ v 38 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ ¬ v 37 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b158 : ¬ v 158 := u3x1 h.g55.c7359 (neg2 b373) b34
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b15 : ¬ v 15 := u16x0 (d14688 v h) (neg2 b95) (neg2 b2) b180 (neg2 b41) b199 (neg2 b24) (neg2 b373) (neg2 b275) (neg2 b38) b189 (neg2 b311) b153 (neg2 b37) b33 (neg2 b225)
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  have b18 : ¬ v 18 := u4x0 h.g5.c489 (neg2 b24) (neg2 b58) (neg2 b64)
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  exact u15x15 (d14644 v h) (neg2 b64) b67 b18 b158 b194 b34 b40 (neg2 b24) (neg2 b41) b199 (neg2 b21) (neg2 b58) b66 (neg2 b3) b68

theorem d14690 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 68 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 38 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b284 : ¬ v 284 := u3x0 h.g47.c6620 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b35 : v 35 := u3x2 h.g55.c7360 (neg2 b373) (neg2 b163)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b345 : ¬ v 345 := u3x0 h.g52.c7132 (neg2 b184) b40
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b180 : ¬ v 180 := u5x0 (d14684 v h) (neg2 b373) (neg2 b21) (neg2 b266) (neg2 b37)
  have b2 : v 2 := u12x0 (d14687 v h) b19 (neg2 b373) b283 b339 b367 (neg2 b21) b267 (neg2 b37) b284 b368 b340
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b158 : ¬ v 158 := u3x1 h.g55.c7359 (neg2 b373) b34
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b95 : ¬ v 95 := u18x0 (d14689 v h) (neg2 b2) b180 (neg2 b41) b199 (neg2 b24) (neg2 b373) b68 b67 b66 (neg2 b275) (neg2 b38) b189 (neg2 b311) b153 (neg2 b37) b33 (neg2 b225)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b194 : ¬ v 194 := u3x1 h.g52.c7135 (neg2 b346) b34
  have b23 : v 23 := u3x2 h.g49.c6849 (neg2 b311) (neg2 b216)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b15 : ¬ v 15 := u9x1 (d14685 v h) (neg2 b23) b180 (neg2 b24) (neg2 b21) (neg2 b275) b189 b153 (neg2 b37)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b58 : ¬ v 58 := u15x11 (d14644 v h) (neg2 b64) b67 b18 b158 b194 b34 b40 (neg2 b24) (neg2 b41) b199 (neg2 b21) b66 (neg2 b3) b68
  have b182 : v 182 := u4x2 h.g28.c3656 (neg2 b184) b181 b183
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b63 : ¬ v 63 := u4x2 h.g6.c504 (neg2 b23) (neg2 b24) (neg2 b64)
  have b70 : v 70 := u5x2 h.g20.c2879 b58 b61 b63 (neg2 b96)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b16 : v 16 := u3x2 h.g27.c3642 (neg2 b182) (neg2 b70)
  exact u4x4 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57) (neg2 b64)

theorem d14691 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 24 ∨ v 373 ∨ v 68 ∨ v 67 ∨ v 66 ∨ ¬ v 275 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b256 : ¬ v 256 := u5x4 h.g44.c6128 b15 b40 b153 b189
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b184 : v 184 := u4x1 h.g44.c6072 b148 b220 b256
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b182 : v 182 := u4x2 h.g28.c3656 (neg2 b184) b181 b183
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b86 : v 86 := u2x1 h.g27.c3640 (neg2 b182)
  have b383 : v 383 := u4x2 h.g56.c7456 (neg2 b96) b382 b384
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b59 : v 59 := u3x2 h.g56.c7443 (neg2 b383) (neg2 b163)
  have b19 : ¬ v 19 := u6x2 (d8587 v h) b66 b68 (neg2 b43) b67 (neg2 b59)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  exact u4x4 (d8012 v h) (neg2 b225) b17 b199 b41

theorem d14692 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 15 ∨ ¬ v 24 ∨ ¬ v 275 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g49.c6849 (neg2 b311) (neg2 b216)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d14693 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ v 23 ∨ v 39 ∨ ¬ v 13 ∨ v 76 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 15 ∨ ¬ v 11 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u4x2 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b64)
  have b63 : ¬ v 63 := u4x2 h.g2.c196 (neg2 b13) (neg2 b15) (neg2 b64)
  have b59 : v 59 := u5x0 h.g21.c2923 b73 b62 b63 b76
  have b47 : v 47 := u5x2 h.g43.c5984 b23 b39 b199 b63
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d14694 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 220 ∨ ¬ v 95 ∨ ¬ v 184 ∨ v 76 ∨ ¬ v 41 ∨ v 199 ∨ v 356 ∨ ¬ v 15 ∨ v 40 ∨ ¬ v 24 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 266 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b38)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b64 : ¬ v 64 := u12x0 (d14693 v h) (neg2 b57) b23 b39 (neg2 b13) b76 (neg2 b41) b199 (neg2 b15) (neg2 b11) b75 b73
  have b16 : v 16 := u5x0 h.g44.c6222 b40 (neg2 b184) (neg2 b220) b64
  have b32 : v 32 := u5x0 h.g45.c6384 b40 (neg2 b184) (neg2 b220) b64
  have b12 : ¬ v 12 := u4x2 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b16)
  have b31 : ¬ v 31 := u4x2 h.g1.c84 (neg2 b13) (neg2 b15) (neg2 b32)
  have b30 : ¬ v 30 := u4x2 h.g1.c83 (neg2 b11) (neg2 b15) (neg2 b32)
  have b6 : v 6 := u5x0 h.g10.c1129 b73 b12 b75 b76
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  exact u4x4 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d14695 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 76 ∨ v 199 ∨ v 356 ∨ v 346 ∨ ¬ v 15 ∨ ¬ v 24 ∨ v 373 ∨ ¬ v 21 ∨ ¬ v 11 ∨ ¬ v 38 ∨ v 189 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b345 : ¬ v 345 := u3x0 h.g52.c7132 (neg2 b184) b40
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : v 223 := u6x2 (d14633 v h) (neg2 b74) b115 b33 b17 (neg2 b225)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b13 : ¬ v 13 := u16x0 (d14694 v h) (neg2 b220) (neg2 b95) (neg2 b184) b76 (neg2 b41) b199 b356 (neg2 b15) b40 (neg2 b24) (neg2 b11) (neg2 b38) (neg2 b266) b75 b73
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b64 : v 64 := u3x2 h.g53.c7215 (neg2 b355) (neg2 b184)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b63 : ¬ v 63 := u4x2 h.g6.c504 (neg2 b23) (neg2 b24) (neg2 b64)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  exact u5x5 h.g42.c5804 b13 b39 b153 b189 b63

theorem d14696 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 57 ∨ ¬ v 180 ∨ v 39 ∨ v 13 ∨ ¬ v 41 ∨ v 356 ∨ ¬ v 163 ∨ ¬ v 106 ∨ v 114 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b59 : v 59 := u3x2 h.g53.c7211 (neg2 b355) (neg2 b163)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b179 : ¬ v 179 := u3x0 h.g27.c3628 (neg2 b84) b39
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d14697 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 376 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 345 ∨ ¬ v 57 ∨ ¬ v 63 ∨ ¬ v 23 ∨ ¬ v 41 ∨ v 366 ∨ v 338 ∨ v 199 ∨ v 310 ∨ v 312 ∨ v 368 ∨ v 340 ∨ v 365 ∨ v 337 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b44 : ¬ v 44 := u4x1 h.g8.c731 (neg2 b41) (neg2 b57) (neg2 b60)
  have b20 : ¬ v 20 := u4x0 h.g6.c497 (neg2 b23) (neg2 b60) (neg2 b63)
  have b168 : ¬ v 168 := u3x1 h.g52.c7129 (neg2 b345) b36
  have b240 : ¬ v 240 := u5x4 h.g39.c5089 b20 b36 b44 b199
  have b132 : ¬ v 132 := u3x1 h.g55.c7386 (neg2 b376) b44
  have b204 : ¬ v 204 := u12x0 (d9401 v h) b368 b340 b312 b310 b366 b338 b365 b337 b309 b20 b5
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d14698 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 13 ∨ v 19 ∨ ¬ v 24 ∨ v 68 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 38 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b373 : ¬ v 373 := u10x0 (d14690 v h) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b15 : v 15 := u12x0 (d14691 v h) (neg2 b24) b373 b68 b67 b66 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b216 : ¬ v 216 := u5x0 (d14692 v h) (neg2 b15) (neg2 b24) (neg2 b275) (neg2 b311)
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b184 : ¬ v 184 := u16x0 (d14695 v h) b76 b199 b356 b346 (neg2 b15) (neg2 b24) b373 (neg2 b21) (neg2 b11) (neg2 b38) b189 (neg2 b266) b33 b17 (neg2 b225)
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b343 : ¬ v 343 := u2x0 h.g52.c7108 b216
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b180 : v 180 := u9x2 (d14685 v h) (neg2 b23) (neg2 b15) (neg2 b24) (neg2 b21) (neg2 b275) b189 b153 (neg2 b37)
  have b252 : ¬ v 252 := u5x4 h.g42.c5803 b13 b39 b153 b189
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b64 : ¬ v 64 := u4x3 h.g6.c504 (neg2 b23) (neg2 b24) (neg2 b63)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b223 : ¬ v 223 := u11x0 (d14696 v h) (neg2 b57) (neg2 b180) b39 b13 (neg2 b41) b356 (neg2 b163) (neg2 b106) b114 b33
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b345 : v 345 := u4x1 h.g52.c7149 (neg2 b83) b346 b347
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b171 : ¬ v 171 := u3x0 h.g27.c3580 (neg2 b96) b61
  have b35 : v 35 := u3x2 h.g52.c7128 (neg2 b345) (neg2 b163)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b5 : ¬ v 5 := u4x0 h.g1.c100 (neg2 b11) (neg2 b35) (neg2 b38)
  have b326 : ¬ v 326 := u3x0 h.g50.c6975 (neg2 b148) b64
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b59 : v 59 := u3x2 h.g26.c3522 (neg2 b162) (neg2 b96)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g8.c688 (neg2 b35) (neg2 b38) (neg2 b59)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b300 : ¬ v 300 := u3x0 h.g48.c6757 (neg2 b212) b62
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  have b377 : ¬ v 377 := u3x0 h.g55.c7395 (neg2 b208) b45
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b378 : ¬ v 378 := u2x0 h.g55.c7398 b256
  have b376 : v 376 := u4x1 h.g55.c7406 (neg2 b88) b377 b378
  have b60 : ¬ v 60 := u20x0 (d14697 v h) (neg2 b376) (neg2 b59) b5 (neg2 b35) (neg2 b345) (neg2 b57) (neg2 b63) (neg2 b23) (neg2 b41) b366 b338 b199 b310 b312 b368 b340 b365 b337 b309
  have b132 : ¬ v 132 := u3x1 h.g56.c7436 (neg2 b382) b60
  have b79 : v 79 := u5x3 h.g21.c3053 b60 b61 b62 (neg2 b96)
  have b29 : v 29 := u5x0 h.g41.c5364 b132 b45 (neg2 b208) b61
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  exact u3x3 h.g52.c7103 (neg2 b342) (neg2 b163) b27

theorem d14699 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 19 ∨ ¬ v 24 ∨ v 68 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 38 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b373 : ¬ v 373 := u10x0 (d14690 v h) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b15 : v 15 := u12x0 (d14691 v h) (neg2 b24) b373 b68 b67 b66 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b216 : ¬ v 216 := u5x0 (d14692 v h) (neg2 b15) (neg2 b24) (neg2 b275) (neg2 b311)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b23 : ¬ v 23 := u13x0 (d14698 v h) b13 b19 (neg2 b24) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  exact u6x6 (d14633 v h) (neg2 b74) b115 b223 b33 b17 (neg2 b225)

theorem d14700 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 57 ∨ ¬ v 49 ∨ v 76 ∨ ¬ v 41 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  exact u4x4 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49) (neg2 b54)

theorem d14701 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 24 ∨ v 68 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 38 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b373 : ¬ v 373 := u10x0 (d14690 v h) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b15 : v 15 := u12x0 (d14691 v h) (neg2 b24) b373 b68 b67 b66 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b216 : ¬ v 216 := u5x0 (d14692 v h) (neg2 b15) (neg2 b24) (neg2 b275) (neg2 b311)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b184 : ¬ v 184 := u16x0 (d14695 v h) b76 b199 b356 b346 (neg2 b15) (neg2 b24) b373 (neg2 b21) (neg2 b11) (neg2 b38) b189 (neg2 b266) b33 b17 (neg2 b225)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b13 : v 13 := u12x0 (d14699 v h) b19 (neg2 b24) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b39 : ¬ v 39 := u4x3 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b38)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : v 223 := u6x2 (d14633 v h) (neg2 b74) b115 b33 b17 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b64 : ¬ v 64 := u12x0 (d14693 v h) (neg2 b57) b23 b39 (neg2 b13) b76 (neg2 b41) b199 (neg2 b15) (neg2 b11) b75 b73
  have b59 : ¬ v 59 := u7x0 (d14700 v h) (neg2 b57) (neg2 b49) b76 (neg2 b41) b75 b73
  have b62 : v 62 := u5x2 h.g21.c2922 b59 b73 (neg2 b95) b64
  have b54 : ¬ v 54 := u4x1 h.g9.c761 (neg2 b49) (neg2 b57) (neg2 b62)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  exact u4x4 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49) (neg2 b51)

theorem d14702 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 68 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 38 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b373 : ¬ v 373 := u10x0 (d14690 v h) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b15 : v 15 := u12x0 (d14691 v h) (neg2 b24) b373 b68 b67 b66 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b19 : v 19 := u11x0 (d14701 v h) (neg2 b24) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b5 : v 5 := u4x2 (d8469 v h) (neg2 b163) b35 (neg2 b19)
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d14703 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 83 ∨ ¬ v 275 ∨ ¬ v 311 ∨ ¬ v 163 ∨ ¬ v 37 ∨ v 347 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b5 : v 5 := u4x2 (d8469 v h) (neg2 b163) b35 (neg2 b19)
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b23 : v 23 := u3x2 h.g49.c6849 (neg2 b311) (neg2 b216)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d14704 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 382 ∨ ¬ v 96 ∨ v 76 ∨ v 24 ∨ ¬ v 11 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  have b127 : ¬ v 127 := u3x1 h.g55.c7435 (neg2 b382) b59
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b64 : ¬ v 64 := u4x3 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b62)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  exact u4x4 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43) (neg2 b48)

theorem d14705 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 41 ∨ v 199 ∨ v 40 ∨ ¬ v 382 ∨ ¬ v 96 ∨ v 76 ∨ v 24 ∨ ¬ v 11 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b59 : v 59 := u11x0 (d14704 v h) (neg2 b5) (neg2 b41) b199 (neg2 b382) (neg2 b96) b76 b24 (neg2 b11) b75 b73
  have b64 : ¬ v 64 := u4x3 h.g2.c186 (neg2 b5) (neg2 b15) (neg2 b59)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b48 : v 48 := u5x2 h.g44.c6309 b24 b40 b199 b64
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  exact u4x4 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46) (neg2 b48)

theorem d14706 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 127 ∨ v 199 ∨ v 40 ∨ ¬ v 15 ∨ v 24 ∨ v 22 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b48 : v 48 := u5x2 h.g44.c6307 b24 b40 b199 b235
  exact u4x4 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46) (neg2 b48)

theorem d14707 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 35 ∨ v 127 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 382 ∨ v 76 ∨ v 24 ∨ v 68 ∨ v 67 ∨ v 66 ∨ ¬ v 11 ∨ ¬ v 163 ∨ v 75 ∨ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b64 : v 64 := u5x4 h.g44.c6255 b24 b127 b48 b199
  have b59 : v 59 := u5x0 h.g21.c2917 b73 b62 b75 b76
  have b261 : ¬ v 261 := u3x0 (d7551 v h) (neg2 b64) (neg2 b382)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b3 : v 3 := u7x3 (d8760 v h) b68 b66 b67 (neg2 b6) b33 (neg2 b35)
  exact u4x4 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57) (neg2 b59)

theorem d14708 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 38 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b373 : ¬ v 373 := u10x0 (d14690 v h) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b24 : ¬ v 24 := u10x0 (d14702 v h) b68 b67 (neg2 b275) (neg2 b38) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b220 : ¬ v 220 := u3x1 h.g49.c6850 (neg2 b311) b24
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b40 : ¬ v 40 := u4x3 h.g1.c111 (neg2 b11) (neg2 b15) (neg2 b38)
  have b19 : ¬ v 19 := u7x0 (d14703 v h) (neg2 b83) (neg2 b275) (neg2 b311) (neg2 b163) (neg2 b37) b347
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b5 : ¬ v 5 := u11x0 (d14705 v h) (neg2 b41) b199 b40 (neg2 b382) (neg2 b96) b76 b24 (neg2 b11) b75 b73
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : v 235 := u8x0 (d14706 v h) b127 b199 b40 (neg2 b15) b24 b22 (neg2 b11)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b46 : ¬ v 46 := u16x0 (d14707 v h) (neg2 b35) b127 (neg2 b41) b199 (neg2 b382) b76 b24 b68 b67 b66 (neg2 b11) (neg2 b163) b75 b33 b73
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b62 : v 62 := u5x4 h.g42.c5605 b22 b127 b46 b199
  have b248 : ¬ v 248 := u5x4 h.g42.c5604 b22 b127 b46 b199
  have b59 : ¬ v 59 := u4x3 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b61 : ¬ v 61 := u4x2 h.g8.c695 (neg2 b37) (neg2 b38) (neg2 b62)
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b207 : ¬ v 207 := u3x0 h.g29.c3812 (neg2 b96) b61
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b138 : ¬ v 138 := u3x0 h.g24.c3363 (neg2 b87) b46
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b90 : v 90 := u2x1 h.g29.c3789 (neg2 b205)
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d14709 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 222 ∨ v 114 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d14710 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 24 ∨ ¬ v 41 ∨ v 180 ∨ ¬ v 373 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 95 ∨ ¬ v 275 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ v 267 ∨ ¬ v 37 ∨ v 75 ∨ v 284 ∨ v 368 ∨ v 340 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b216 : ¬ v 216 := u5x0 (d14692 v h) (neg2 b15) (neg2 b24) (neg2 b275) (neg2 b311)
  have b23 : ¬ v 23 := u9x0 (d14685 v h) (neg2 b15) b180 (neg2 b24) (neg2 b21) (neg2 b275) b189 b153 (neg2 b37)
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b2 : v 2 := u12x0 (d14687 v h) b19 (neg2 b373) b283 b339 b367 (neg2 b21) b267 (neg2 b37) b284 b368 b340
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b158 : ¬ v 158 := u3x1 h.g55.c7359 (neg2 b373) b34
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b14 : v 14 := u3x2 h.g45.c6436 (neg2 b261) (neg2 b144)
  have b64 : ¬ v 64 := u12x0 (d14693 v h) (neg2 b57) b23 b39 (neg2 b13) b76 (neg2 b41) b199 (neg2 b15) (neg2 b11) b75 b73
  have b16 : ¬ v 16 := u4x3 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14)
  exact u5x5 h.g44.c6219 b16 b40 (neg2 b184) b194 b64

theorem d14711 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 11 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  exact u5x5 h.g10.c1129 b6 b73 b12 b75 b76

theorem d14712 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 302 ∨ ¬ v 24 ∨ ¬ v 41 ∨ v 180 ∨ ¬ v 373 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 95 ∨ v 67 ∨ ¬ v 275 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ v 267 ∨ ¬ v 163 ∨ v 68 ∨ ¬ v 37 ∨ v 75 ∨ v 33 ∨ v 284 ∨ v 368 ∨ v 340 ∨ v 73 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b15 : ¬ v 15 := u20x0 (d14710 v h) (neg2 b5) (neg2 b24) (neg2 b41) b180 (neg2 b373) (neg2 b35) b76 (neg2 b95) (neg2 b275) b189 (neg2 b311) b153 b267 (neg2 b37) b75 b284 b368 b340 b73
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b14 : ¬ v 14 := u7x0 (d14711 v h) (neg2 b13) (neg2 b5) b76 (neg2 b11) b75 b73
  have b261 : ¬ v 261 := u3x0 h.g45.c6436 (neg2 b144) b14
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b3 : v 3 := u7x3 (d8760 v h) b68 b66 b67 (neg2 b6) b33 (neg2 b35)
  exact u4x4 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57) (neg2 b64)

theorem d14713 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 373 ∨ ¬ v 21 ∨ ¬ v 266 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b34 : v 34 := u3x2 h.g55.c7359 (neg2 b373) (neg2 b158)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d14714 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 122 ∨ v 40 ∨ v 355 ∨ ¬ v 24 ∨ ¬ v 95 ∨ ¬ v 21 ∨ ¬ v 208 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b58 : ¬ v 58 := u4x2 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b64)
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d14715 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 194 ∨ v 158 ∨ v 66 ∨ v 159 ∨ v 40 ∨ v 355 ∨ ¬ v 24 ∨ ¬ v 41 ∨ v 160 ∨ v 199 ∨ ¬ v 35 ∨ ¬ v 95 ∨ v 67 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 189 ∨ v 153 ∨ ¬ v 163 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b18 : ¬ v 18 := u10x0 (d14714 v h) (neg2 b122) b40 b355 (neg2 b24) (neg2 b95) (neg2 b21) (neg2 b208) b189 b153
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b256 : ¬ v 256 := u5x4 h.g44.c6128 b15 b40 b153 b189
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b378 : ¬ v 378 := u2x0 h.g55.c7398 b256
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  have b59 : v 59 := u3x2 h.g26.c3514 (neg2 b161) (neg2 b95)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  exact u15x15 (d14644 v h) (neg2 b64) b67 b18 b158 b194 b34 b40 (neg2 b24) (neg2 b41) b199 (neg2 b21) (neg2 b58) b66 (neg2 b3) b68

theorem d14716 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 67 ∨ ¬ v 275 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b38 : ¬ v 38 := u9x3 (d14708 v h) b68 b67 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b374 : ¬ v 374 := u3x0 h.g55.c7371 (neg2 b212) b38
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b284 : ¬ v 284 := u3x0 h.g47.c6620 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b373 : v 373 := u4x1 h.g55.c7381 (neg2 b84) b374 b375
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b180 : ¬ v 180 := u5x0 (d14684 v h) (neg2 b373) (neg2 b21) (neg2 b266) (neg2 b37)
  have b176 : ¬ v 176 := u3x1 h.g55.c7363 (neg2 b373) b38
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b5 : ¬ v 5 := u25x0 (d14712 v h) b302 (neg2 b24) (neg2 b41) b180 (neg2 b373) (neg2 b35) b76 (neg2 b95) b67 (neg2 b275) b189 (neg2 b311) b153 b267 (neg2 b163) b68 (neg2 b37) b75 b33 b284 b368 b340 b73 b304
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b158 : ¬ v 158 := u5x0 (d14713 v h) (neg2 b373) (neg2 b21) (neg2 b266) (neg2 b37)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b18 : ¬ v 18 := u10x0 (d14714 v h) (neg2 b122) b40 b355 (neg2 b24) (neg2 b95) (neg2 b21) (neg2 b208) b189 b153
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  have b15 : v 15 := u20x0 (d14715 v h) b194 b158 b66 b159 b40 b355 (neg2 b24) (neg2 b41) b160 b199 (neg2 b35) (neg2 b95) b67 (neg2 b21) (neg2 b275) b189 b153 (neg2 b163) b68
  have b216 : ¬ v 216 := u5x0 (d14692 v h) (neg2 b15) (neg2 b24) (neg2 b275) (neg2 b311)
  have b23 : ¬ v 23 := u9x0 (d14685 v h) (neg2 b15) b180 (neg2 b24) (neg2 b21) (neg2 b275) b189 b153 (neg2 b37)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b14 : v 14 := u3x2 h.g45.c6436 (neg2 b261) (neg2 b144)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g43.c5957 b23 (neg2 b144) b47 b199 b63

theorem d14717 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 383 ∨ v 40 ∨ ¬ v 24 ∨ ¬ v 2 ∨ v 194 ∨ v 158 ∨ v 39 ∨ ¬ v 23 ∨ ¬ v 96 ∨ v 38 ∨ ¬ v 21 ∨ ¬ v 11 ∨ ¬ v 208 ∨ v 189 ∨ ¬ v 212 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b13 : ¬ v 13 := u4x0 h.g0.c56 (neg2 b15) (neg2 b23) (neg2 b24)
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b64 : ¬ v 64 := u4x3 h.g6.c504 (neg2 b23) (neg2 b24) (neg2 b63)
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b16 : v 16 := u5x0 h.g44.c6210 b40 b158 b194 b64
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b12 : ¬ v 12 := u4x2 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b16)
  have b58 : v 58 := u3x2 h.g55.c7434 (neg2 b382) (neg2 b122)
  have b62 : v 62 := u5x4 h.g42.c5563 b12 b38 b158 (neg2 b212)
  exact u4x4 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58) (neg2 b62)

theorem d14718 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 2 ∨ v 194 ∨ v 158 ∨ ¬ v 23 ∨ ¬ v 345 ∨ ¬ v 96 ∨ v 38 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 189 ∨ ¬ v 212 ∨ v 153 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b184 : ¬ v 184 := u3x1 h.g52.c7132 (neg2 b345) b40
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b15 : ¬ v 15 := u17x0 (d14717 v h) b383 b40 (neg2 b24) (neg2 b2) b194 b158 b39 (neg2 b23) (neg2 b96) b38 (neg2 b21) (neg2 b11) (neg2 b208) b189 (neg2 b212) b153
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b256 : ¬ v 256 := u5x4 h.g44.c6128 b15 b40 b153 b189
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d14719 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 345 ∨ ¬ v 96 ∨ v 38 ∨ ¬ v 275 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ ¬ v 266 ∨ ¬ v 37 ∨ ¬ v 74 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b3 : v 3 := u4x0 (d7967 v h) (neg2 b225) b194 b158
  have b24 : ¬ v 24 := u14x0 (d14718 v h) (neg2 b2) b194 b158 (neg2 b23) (neg2 b345) (neg2 b96) b38 (neg2 b21) (neg2 b275) b189 (neg2 b212) b153 (neg2 b37)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b220 : ¬ v 220 := u3x1 h.g49.c6850 (neg2 b311) b24
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b64 : ¬ v 64 := u3x1 (d7551 v h) (neg2 b261) (neg2 b382)
  have b16 : v 16 := u5x0 h.g44.c6183 (neg2 b148) b158 b194 b64
  have b48 : v 48 := u5x2 h.g44.c6282 b24 (neg2 b148) b199 b64
  exact u4x4 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41) (neg2 b48)

theorem d14720 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 275 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b38 : ¬ v 38 := u9x3 (d14708 v h) b68 b67 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b346 : ¬ v 346 := u3x0 h.g52.c7139 (neg2 b212) b38
  have b223 : ¬ v 223 := u8x0 (d14716 v h) b67 (neg2 b275) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b19 : ¬ v 19 := u7x0 (d14703 v h) (neg2 b83) (neg2 b275) (neg2 b311) (neg2 b163) (neg2 b37) b347
  have b345 : v 345 := u4x1 h.g52.c7149 (neg2 b83) b346 b347
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b18 : v 18 := u14x0 (d14719 v h) (neg2 b41) b199 (neg2 b345) (neg2 b96) b38 (neg2 b275) b189 (neg2 b311) b153 (neg2 b266) (neg2 b37) (neg2 b74) (neg2 b225)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b158 : ¬ v 158 := u3x1 h.g52.c7127 (neg2 b345) b34
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b58 : ¬ v 58 := u4x2 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b63)
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b383 : v 383 := u4x2 h.g56.c7456 (neg2 b96) b382 b384
  have b184 : v 184 := u2x1 h.g56.c7440 (neg2 b383)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b40 : v 40 := u3x2 h.g52.c7132 (neg2 b345) (neg2 b184)
  exact u4x4 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d14721 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  exact u6x6 (d14633 v h) (neg2 b74) b115 b223 b33 b17 (neg2 b225)

theorem d14722 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 18 ∨ ¬ v 274 ∨ ¬ v 266 := by
  apply Classical.byContradiction
  intro rejected
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b13 : v 13 := u3x2 h.g46.c6543 (neg2 b274) (neg2 b180)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d14723 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 63 ∨ ¬ v 23 ∨ ¬ v 18 ∨ ¬ v 2 ∨ v 189 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b64 : ¬ v 64 := u4x3 h.g6.c504 (neg2 b23) (neg2 b24) (neg2 b63)
  exact u5x5 h.g44.c6129 b15 b40 b153 b189 b64

theorem d14724 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 223 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b275 : ¬ v 275 := u7x1 (d14720 v h) b67 (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b180 : ¬ v 180 := u4x0 (d14722 v h) (neg2 b18) (neg2 b274) (neg2 b266)
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b38 : v 38 := u3x2 h.g52.c7139 (neg2 b346) (neg2 b212)
  have b23 : v 23 := u3x2 h.g49.c6849 (neg2 b311) (neg2 b216)
  have b13 : ¬ v 13 := u9x1 (d14669 v h) (neg2 b18) (neg2 b216) (neg2 b163) (neg2 b2) (neg2 b5) (neg2 b74) b312 b309
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b303 : ¬ v 303 := u3x0 h.g48.c6783 (neg2 b216) b13
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b24 : ¬ v 24 := u9x0 (d14723 v h) (neg2 b63) (neg2 b23) (neg2 b18) (neg2 b2) b189 b153 (neg2 b21) (neg2 b37)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b59 : ¬ v 59 := u7x0 (d14700 v h) (neg2 b57) (neg2 b49) b76 (neg2 b41) b75 b73
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c761 (neg2 b49) (neg2 b57) (neg2 b62)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  exact u4x4 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49) (neg2 b51)

theorem d14725 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 279 ∨ ¬ v 230 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 69 ∨ ¬ v 3 ∨ v 194 ∨ v 158 ∨ ¬ v 5 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b58 : v 58 := u3x2 h.g55.c7434 (neg2 b382) (neg2 b122)
  have b64 : ¬ v 64 := u3x1 (d7551 v h) (neg2 b261) (neg2 b382)
  have b136 : ¬ v 136 := u3x1 h.g56.c7437 (neg2 b382) b61
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b16 : v 16 := u5x0 h.g44.c6183 (neg2 b148) b158 b194 b64
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b6 : ¬ v 6 := u4x2 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b16)
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  exact u5x5 h.g46.c6594 (neg2 b69) b277 b278 b279 b280

theorem d14726 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 23 ∨ ¬ v 69 ∨ ¬ v 3 ∨ v 194 ∨ v 158 ∨ ¬ v 96 ∨ ¬ v 83 ∨ ¬ v 274 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ ¬ v 266 ∨ ¬ v 21 ∨ v 67 ∨ v 68 ∨ ¬ v 37 ∨ v 347 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b252 : ¬ v 252 := u5x4 h.g42.c5803 b13 b39 b153 b189
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b303 : ¬ v 303 := u3x0 h.g48.c6783 (neg2 b216) b13
  have b383 : ¬ v 383 := u3x0 h.g56.c7445 (neg2 b172) b61
  have b38 : v 38 := u3x2 h.g52.c7139 (neg2 b346) (neg2 b212)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b230 : v 230 := u5x4 h.g43.c5883 b14 b39 b158 b194
  have b279 : ¬ v 279 := u3x0 h.g46.c6584 (neg2 b216) b14
  have b382 : ¬ v 382 := u11x0 (d14725 v h) b279 (neg2 b230) (neg2 b57) b61 (neg2 b69) (neg2 b3) b194 b158 (neg2 b5) (neg2 b163)
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b40 : v 40 := u3x2 h.g52.c7140 (neg2 b346) (neg2 b220)
  exact u4x4 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d14727 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 122 ∨ ¬ v 96 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 311 ∨ v 153 ∨ ¬ v 163 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b59 : ¬ v 59 := u4x2 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b63)
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b64 : ¬ v 64 := u4x3 h.g6.c504 (neg2 b23) (neg2 b24) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g0.c56 (neg2 b13) (neg2 b23) (neg2 b24)
  exact u5x5 h.g44.c6129 b15 b40 b153 b189 b64

theorem d14728 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 223 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b18 : ¬ v 18 := u7x0 (d14724 v h) b223 (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  have b3 : v 3 := u4x0 (d7967 v h) (neg2 b225) b194 b158
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b275 : ¬ v 275 := u7x1 (d14720 v h) b67 (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b13 : v 13 := u19x0 (d14726 v h) (neg2 b23) (neg2 b69) (neg2 b3) b194 b158 (neg2 b96) (neg2 b83) (neg2 b274) b189 (neg2 b311) b153 (neg2 b266) (neg2 b21) b67 b68 (neg2 b37) b347 b304
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b63 : ¬ v 63 := u13x0 (d14727 v h) (neg2 b13) (neg2 b23) (neg2 b122) (neg2 b96) (neg2 b5) (neg2 b2) b189 (neg2 b311) b153 (neg2 b163) (neg2 b21) (neg2 b37)
  have b14 : v 14 := u5x0 h.g43.c5885 b39 b158 b194 b63
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b43 : v 43 := u8x2 (d10763 v h) b75 b76 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d14729 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b115 : v 115 := u6x1 (d14633 v h) (neg2 b74) b223 b33 b17 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b23 : ¬ v 23 := u7x0 (d14728 v h) b223 (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b216 : ¬ v 216 := u3x1 h.g49.c6849 (neg2 b311) b23
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d14730 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 354 ∨ v 76 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b354 : v 354 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b14 : v 14 := u3x2 h.g45.c6436 (neg2 b261) (neg2 b144)
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  exact u4x4 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57) (neg2 b62)

theorem d14731 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b223 : v 223 := u6x0 (d14729 v h) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b275 : ¬ v 275 := u7x1 (d14720 v h) b67 (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b216 : ¬ v 216 := u3x1 h.g49.c6849 (neg2 b311) b23
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b143 : v 143 := u4x3 h.g25.c3399 (neg2 b144) b141 b142
  have b261 : ¬ v 261 := u7x0 (d14730 v h) (neg2 b354) b76 (neg2 b5) (neg2 b2) b75 b73
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x1 (d14562 v h) (neg2 b266) b261
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b373 : ¬ v 373 := u5x1 (d14713 v h) (neg2 b158) (neg2 b21) (neg2 b266) (neg2 b37)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b305 : ¬ v 305 := u3x0 h.g48.c6800 (neg2 b144) b14
  have b72 : ¬ v 72 := u3x1 h.g25.c3393 (neg2 b143) b14
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b41 : v 41 := u5x2 h.g34.c4276 b17 b33 b199 (neg2 b225)
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c221 (neg2 b10) (neg2 b21) (neg2 b24)
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b307 : ¬ v 307 := u3x0 h.g48.c6817 (neg2 b220) b16
  have b61 : ¬ v 61 := u4x2 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b64)
  have b58 : ¬ v 58 := u4x2 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b64)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  have b122 : ¬ v 122 := u3x1 h.g53.c7202 (neg2 b354) b58
  have b70 : v 70 := u5x2 h.g20.c2875 b58 b61 (neg2 b95) b72
  have b230 : v 230 := u5x4 h.g44.c6172 b16 b122 b48 b194
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d14732 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 23 ∨ ¬ v 84 ∨ ¬ v 274 ∨ v 189 ∨ v 153 ∨ ¬ v 266 ∨ ¬ v 21 ∨ ¬ v 37 ∨ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b373 : ¬ v 373 := u5x1 (d14713 v h) (neg2 b158) (neg2 b21) (neg2 b266) (neg2 b37)
  have b180 : ¬ v 180 := u4x0 (d14722 v h) (neg2 b18) (neg2 b274) (neg2 b266)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u5x4 h.g42.c5803 b13 b39 b153 b189
  have b216 : ¬ v 216 := u3x1 h.g55.c7372 (neg2 b374) b39
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d14733 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 354 ∨ ¬ v 3 ∨ ¬ v 23 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 95 ∨ ¬ v 274 ∨ v 189 ∨ ¬ v 212 ∨ v 153 ∨ ¬ v 163 ∨ ¬ v 21 ∨ v 67 ∨ v 68 ∨ ¬ v 37 ∨ v 75 ∨ v 375 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b252 : ¬ v 252 := u5x4 h.g42.c5803 b13 b39 b153 b189
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b374 : ¬ v 374 := u3x0 h.g55.c7372 (neg2 b216) b39
  have b214 : v 214 := u4x2 h.g30.c3863 (neg2 b216) b213 b215
  have b62 : v 62 := u3x2 h.g53.c7222 (neg2 b356) (neg2 b212)
  have b373 : v 373 := u4x1 h.g55.c7381 (neg2 b84) b374 b375
  have b90 : v 90 := u2x1 h.g30.c3847 (neg2 b214)
  have b66 : ¬ v 66 := u3x1 h.g30.c3848 (neg2 b214) b13
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b35 : v 35 := u3x2 h.g55.c7360 (neg2 b373) (neg2 b163)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b51)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b49 : v 49 := u5x0 h.g19.c2477 b53 (neg2 b90) b67 b56
  have b6 : v 6 := u5x0 h.g10.c1129 b73 b12 b75 b76
  exact u4x4 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d14734 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 274 ∨ ¬ v 266 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d14735 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b275 : ¬ v 275 := u7x1 (d14720 v h) b67 (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b223 : v 223 := u6x0 (d14729 v h) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b23 : v 23 := u6x0 (d14731 v h) (neg2 b311) (neg2 b266) b33 b17 (neg2 b225)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b158 : ¬ v 158 := u10x0 (d14732 v h) (neg2 b23) (neg2 b84) (neg2 b274) b189 b153 (neg2 b266) (neg2 b21) (neg2 b37) b375
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b354 : ¬ v 354 := u7x1 (d14730 v h) (neg2 b261) b76 (neg2 b5) (neg2 b2) b75 b73
  have b13 : v 13 := u19x0 (d14733 v h) b354 (neg2 b3) (neg2 b23) (neg2 b84) b76 (neg2 b95) (neg2 b274) b189 (neg2 b212) b153 (neg2 b163) (neg2 b21) b67 b68 (neg2 b37) b75 b375 b73
  have b184 : ¬ v 184 := u5x0 (d14734 v h) (neg2 b13) (neg2 b23) (neg2 b274) (neg2 b266)
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b216 : ¬ v 216 := u3x1 h.g55.c7372 (neg2 b374) b39
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g0.c56 (neg2 b13) (neg2 b23) (neg2 b24)
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b64 : v 64 := u5x4 h.g44.c6129 b15 b40 b153 b189
  have b61 : v 61 := u3x2 h.g53.c7213 (neg2 b355) (neg2 b172)
  exact u4x4 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b61) (neg2 b64)

theorem d14736 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b311 : ¬ v 311 := u5x0 (d14735 v h) (neg2 b266) b33 b17 (neg2 b225)
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b76 : v 76 := u5x4 h.g16.c1942 b35 b73 b38 b75
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d14737 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 38 ∨ ¬ v 23 ∨ ¬ v 216 ∨ v 34 ∨ ¬ v 12 ∨ ¬ v 18 ∨ v 153 ∨ v 261 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : ¬ v 10 := u4x0 h.g2.c219 (neg2 b12) (neg2 b21) (neg2 b22)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b11 : ¬ v 11 := u4x0 h.g0.c54 (neg2 b13) (neg2 b22) (neg2 b23)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  exact u4x4 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b58) (neg2 b62)

theorem d14738 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 96 ∨ v 156 ∨ ¬ v 35 ∨ v 34 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 158 ∨ v 189 ∨ ¬ v 21 ∨ v 67 ∨ v 68 ∨ v 75 ∨ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : v 3 := u8x7 (d12338 v h) b2 b156 b67 b33 (neg2 b35) b155 (neg2 b6)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  exact u5x5 h.g21.c2918 b59 b73 b62 b75 (neg2 b96)

theorem d14739 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 302 ∨ v 61 ∨ v 275 ∨ ¬ v 23 ∨ ¬ v 346 ∨ ¬ v 49 ∨ v 163 ∨ v 34 ∨ ¬ v 12 ∨ ¬ v 18 ∨ v 153 ∨ v 261 ∨ v 189 ∨ ¬ v 21 ∨ v 67 ∨ v 68 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : v 346 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b212 : ¬ v 212 := u3x1 h.g52.c7139 (neg2 b346) b38
  have b303 : ¬ v 303 := u2x0 h.g48.c6777 b212
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b22 : ¬ v 22 := u12x0 (d14737 v h) b38 (neg2 b23) (neg2 b216) b34 (neg2 b12) (neg2 b18) b153 b261 b189 (neg2 b21) (neg2 b225)
  have b3 : v 3 := u4x3 (d14555 v h) (neg2 b225) b307 b275
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b62 : v 62 := u5x4 h.g42.c5647 b22 b38 b163 b54
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b57 : ¬ v 57 := u4x2 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b62)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d14740 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 49 ∨ v 163 ∨ ¬ v 12 ∨ ¬ v 18 ∨ v 153 ∨ ¬ v 267 ∨ v 189 ∨ ¬ v 21 ∨ v 67 ∨ v 68 ∨ ¬ v 37 ∨ v 75 ∨ v 222 ∨ v 33 ∨ v 73 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b35 : v 35 := u7x4 (d14598 v h) (neg2 b199) b317 b345 b373 b33 (neg2 b225)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b2 : v 2 := u15x0 (d14738 v h) (neg2 b96) b156 (neg2 b35) b34 (neg2 b12) (neg2 b18) (neg2 b158) b189 (neg2 b21) b67 b68 b75 b33 b73
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b61 : ¬ v 61 := u4x2 h.g6.c500 (neg2 b21) (neg2 b23) (neg2 b63)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b38 : v 38 := u18x0 (d14739 v h) b302 b61 b275 (neg2 b23) (neg2 b346) (neg2 b49) b163 b34 (neg2 b12) (neg2 b18) b153 b261 b189 (neg2 b21) b67 b68 (neg2 b225)
  exact u4x4 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37) (neg2 b38)

theorem d14741 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 13 ∨ ¬ v 374 ∨ ¬ v 95 ∨ ¬ v 18 ∨ v 153 ∨ ¬ v 158 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b216 : ¬ v 216 := u3x1 h.g55.c7372 (neg2 b374) b39
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b58 : ¬ v 58 := u4x2 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b63)
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  exact u3x3 h.g53.c7210 (neg2 b355) (neg2 b158) b58

theorem d14742 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 374 ∨ ¬ v 95 ∨ v 153 ∨ ¬ v 310 ∨ ¬ v 267 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b18 : v 18 := u3x2 h.g49.c6837 (neg2 b310) (neg2 b158)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b23 : ¬ v 23 := u10x0 (d14741 v h) b13 (neg2 b374) (neg2 b95) (neg2 b18) b153 (neg2 b158) b189 (neg2 b21) (neg2 b37)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b180 : ¬ v 180 := u3x1 h.g49.c6841 (neg2 b310) b23
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d14744 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 63 ∨ ¬ v 143 ∨ ¬ v 57 ∨ ¬ v 13 ∨ v 76 ∨ ¬ v 223 ∨ ¬ v 49 ∨ ¬ v 12 ∨ v 75 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b11 : ¬ v 11 := u4x0 h.g2.c194 (neg2 b13) (neg2 b62) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c362 (neg2 b12) (neg2 b62) (neg2 b63)
  have b3 : ¬ v 3 := u4x0 h.g4.c341 (neg2 b12) (neg2 b57) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c761 (neg2 b49) (neg2 b57) (neg2 b62)
  have b5 : v 5 := u5x0 h.g9.c885 b73 b11 b75 b76
  have b72 : ¬ v 72 := u3x1 h.g25.c3393 (neg2 b143) b14
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g30.c3907 (neg2 b223) b3
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  have b2 : v 2 := u5x0 h.g9.c804 b69 b11 b71 b72
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d14745 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 57 ∨ v 194 ∨ v 76 ∨ ¬ v 49 ∨ ¬ v 12 ∨ v 75 ∨ v 73 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u7x4 (d14700 v h) (neg2 b59) (neg2 b57) (neg2 b49) b76 b75 b73
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b3 : v 3 := u4x1 (d7985 v h) (neg2 b225) b194 b41
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  exact u4x4 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49) (neg2 b54)

theorem d14746 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 13 ∨ v 142 ∨ v 194 ∨ ¬ v 116 ∨ v 76 ∨ ¬ v 223 ∨ ¬ v 49 ∨ v 163 ∨ ¬ v 35 ∨ v 34 ∨ ¬ v 310 ∨ ¬ v 267 ∨ v 75 ∨ v 141 ∨ v 73 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b180 : ¬ v 180 := u3x1 h.g49.c6841 (neg2 b310) b23
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b143 : v 143 := u4x3 h.g25.c3399 (neg2 b144) b141 b142
  have b59 : ¬ v 59 := u9x0 (d14745 v h) (neg2 b57) b194 b76 (neg2 b49) (neg2 b12) b75 b73 (neg2 b225)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b127 : ¬ v 127 := u3x1 h.g53.c7203 (neg2 b354) b59
  have b3 : ¬ v 3 := u4x0 h.g4.c341 (neg2 b12) (neg2 b57) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c761 (neg2 b49) (neg2 b57) (neg2 b62)
  have b63 : ¬ v 63 := u11x1 (d14744 v h) (neg2 b62) (neg2 b143) (neg2 b57) (neg2 b13) b76 (neg2 b223) (neg2 b49) (neg2 b12) b75 b73
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : ¬ v 71 := u3x1 h.g30.c3907 (neg2 b223) b3
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b5 : ¬ v 5 := u4x0 h.g1.c157 (neg2 b13) (neg2 b51) (neg2 b55)
  exact u5x5 (d14563 v h) (neg2 b38) (neg2 b35) b5 (neg2 b12) b3

theorem d14747 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u4x0 (d14736 v h) b33 b17 (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b153 : ¬ v 153 := u3x1 h.g49.c6836 (neg2 b310) b17
  have b18 : v 18 := u3x2 h.g49.c6837 (neg2 b310) (neg2 b158)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b35 : v 35 := u7x4 (d14598 v h) (neg2 b199) b317 b345 b373 b33 (neg2 b225)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b163 : ¬ v 163 := u3x1 h.g49.c6838 (neg2 b310) b19
  have b49 : v 49 := u4x1 (d8000 v h) (neg2 b225) b163 b17
  have b83 : ¬ v 83 := u17x0 (d14740 v h) (neg2 b49) b163 (neg2 b12) (neg2 b18) b153 (neg2 b267) b189 (neg2 b21) b67 b68 (neg2 b37) b75 b222 b33 b73 (neg2 b225)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : v 223 := u6x2 (d14633 v h) (neg2 b74) b115 b33 b17 (neg2 b225)
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b318 : ¬ v 318 := u3x0 h.g49.c6908 (neg2 b220) b40
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b13 : v 13 := u9x0 (d14742 v h) (neg2 b374) (neg2 b95) b153 (neg2 b310) (neg2 b267) b189 (neg2 b21) (neg2 b37)
  have b23 : v 23 := u17x0 (d14746 v h) (neg2 b13) b142 b194 (neg2 b116) b76 (neg2 b223) (neg2 b49) b163 (neg2 b35) b34 (neg2 b310) (neg2 b267) b75 b141 b73 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b15 : ¬ v 15 := u4x1 h.g0.c56 (neg2 b13) (neg2 b23) (neg2 b24)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d14748 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b74 : v 74 := u4x0 (d14665 v h) b33 b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b75 : ¬ v 75 := u4x0 (d14666 v h) b33 b17 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b37 : v 37 := u4x0 (d14682 v h) b33 b17 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u4x0 (d14721 v h) b33 b17 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b266 : ¬ v 266 := u4x0 (d14736 v h) b33 b17 (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b310 : ¬ v 310 := u4x0 (d14747 v h) b33 b17 (neg2 b225)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b19 : v 19 := u3x2 h.g49.c6846 (neg2 b311) (neg2 b199)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b76 : v 76 := u5x4 h.g16.c1942 b35 b73 b38 b75
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d14749 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 311 ∨ ¬ v 37 ∨ ¬ v 27 ∨ ¬ v 110 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b19 : v 19 := u3x2 h.g49.c6846 (neg2 b311) (neg2 b199)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b80 : v 80 := u5x4 h.g17.c2026 b36 b77 b38 (neg2 b83)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  exact u5x5 h.g13.c1573 b25 b29 b66 b67 (neg2 b80)

theorem d14750 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 238 ∨ v 202 ∨ v 166 ∨ ¬ v 37 ∨ ¬ v 27 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 21 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b167 : ¬ v 167 := u3x0 h.g26.c3549 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d14751 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 37 ∨ ¬ v 27 ∨ ¬ v 110 ∨ ¬ v 20 ∨ v 79 ∨ v 25 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 76 ∨ v 368 ∨ v 365 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b19 : ¬ v 19 := u11x0 (d14750 v h) b238 b202 b166 (neg2 b37) (neg2 b27) (neg2 b78) (neg2 b20) b25 (neg2 b21) b67
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b267 : ¬ v 267 := u10x0 (d14749 v h) (neg2 b311) (neg2 b37) (neg2 b27) (neg2 b110) (neg2 b20) b25 (neg2 b21) b67 (neg2 b83)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b367 : v 367 := u5x3 h.g54.c7323 (neg2 b76) b365 b366 b368
  have b220 : v 220 := u2x1 h.g54.c7307 (neg2 b367)
  have b22 : v 22 := u3x2 h.g54.c7313 (neg2 b367) (neg2 b212)
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  exact u5x5 h.g17.c2025 b36 b77 b38 b79 b40

theorem d14752 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 27 ∨ ¬ v 110 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b19 : ¬ v 19 := u11x0 (d14750 v h) b238 b202 b166 (neg2 b37) (neg2 b27) (neg2 b78) (neg2 b20) b25 (neg2 b21) b67
  have b311 : ¬ v 311 := u14x0 (d14751 v h) (neg2 b37) (neg2 b27) (neg2 b110) (neg2 b20) b79 b25 (neg2 b21) b67 (neg2 b83) (neg2 b76) b368 b365 b265
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b163 : ¬ v 163 := u3x1 h.g49.c6838 (neg2 b310) b19
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u4x3 (d7994 v h) (neg2 b225) b17 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b22 : v 22 := u3x2 h.g54.c7305 (neg2 b366) (neg2 b176)
  have b24 : v 24 := u3x2 h.g49.c6842 (neg2 b310) (neg2 b184)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  exact u4x4 h.g2.c223 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d14753 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 19 ∨ ¬ v 76 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b163 : ¬ v 163 := u3x1 h.g49.c6838 (neg2 b310) b19
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u4x3 (d7994 v h) (neg2 b225) b17 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b22 : v 22 := u3x2 h.g54.c7305 (neg2 b366) (neg2 b176)
  have b24 : v 24 := u3x2 h.g49.c6842 (neg2 b310) (neg2 b184)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  exact u4x4 h.g2.c223 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d14755 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 36 ∨ ¬ v 24 ∨ ¬ v 22 ∨ ¬ v 220 ∨ ¬ v 41 ∨ v 37 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 79 ∨ v 25 ∨ ¬ v 57 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b40 : v 40 := u5x4 h.g17.c2025 b36 b77 b38 b79
  have b80 : v 80 := u5x4 h.g17.c2080 b36 b37 b38 (neg2 b83)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b32 : ¬ v 32 := u4x3 h.g4.c389 (neg2 b21) (neg2 b24) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29)
  have b132 : v 132 := u5x1 h.g45.c6339 b32 b48 (neg2 b220) b64
  have b11 : v 11 := u6x5 (d12537 v h) (neg2 b80) b210 b174 b246 b30
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d14756 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 36 ∨ ¬ v 24 ∨ ¬ v 22 ∨ ¬ v 220 ∨ ¬ v 212 ∨ ¬ v 20 ∨ v 316 ∨ v 372 ∨ v 344 ∨ v 272 ∨ v 25 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b32 : ¬ v 32 := u4x3 h.g4.c389 (neg2 b21) (neg2 b24) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b343 : ¬ v 343 := u3x0 h.g52.c7115 (neg2 b220) b32
  have b271 : ¬ v 271 := u3x0 h.g46.c6519 (neg2 b220) b32
  have b315 : ¬ v 315 := u3x0 h.g49.c6883 (neg2 b220) b32
  have b371 : ¬ v 371 := u3x0 h.g54.c7346 (neg2 b212) b30
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : ¬ v 168 := u10x8 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 b25
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d14757 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 24 ∨ ¬ v 22 ∨ ¬ v 220 ∨ ¬ v 41 ∨ ¬ v 212 ∨ v 37 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 79 ∨ v 316 ∨ v 372 ∨ v 344 ∨ v 272 ∨ v 25 ∨ ¬ v 57 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b38 : v 38 := u16x0 (d14755 v h) b36 (neg2 b24) (neg2 b22) (neg2 b220) (neg2 b41) b37 (neg2 b78) (neg2 b20) b79 b25 (neg2 b57) (neg2 b21) b67 (neg2 b83) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b29 : ¬ v 29 := u13x0 (d14756 v h) b36 (neg2 b24) (neg2 b22) (neg2 b220) (neg2 b212) (neg2 b20) b316 b372 b344 b272 b25 (neg2 b21)
  have b80 : ¬ v 80 := u5x4 h.g14.c1582 b25 b29 (neg2 b78) b67
  have b60 : v 60 := u5x0 h.g21.c2998 b77 b62 b79 b80
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  exact u4x4 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57) (neg2 b60)

theorem d14758 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 37 ∨ ¬ v 78 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b310 : ¬ v 310 := u5x0 (d14753 v h) b19 (neg2 b76) b17 (neg2 b225)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b199 : ¬ v 199 := u3x1 h.g49.c6846 (neg2 b311) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b163 : v 163 := u4x2 (d7994 v h) (neg2 b225) b17 b199
  have b41 : v 41 := u4x3 (d8012 v h) (neg2 b225) b17 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b367 : v 367 := u5x3 h.g54.c7323 (neg2 b76) b365 b366 b368
  have b220 : v 220 := u2x1 h.g54.c7307 (neg2 b367)
  have b22 : v 22 := u3x2 h.g54.c7313 (neg2 b367) (neg2 b212)
  have b24 : v 24 := u3x2 h.g49.c6850 (neg2 b311) (neg2 b220)
  have b36 : v 36 := u20x0 (d14757 v h) (neg2 b24) (neg2 b22) (neg2 b220) (neg2 b41) (neg2 b212) b37 (neg2 b78) (neg2 b20) b79 b316 b372 b344 b272 b25 (neg2 b57) (neg2 b21) b67 (neg2 b83) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  have b34 : v 34 := u5x0 h.g16.c1920 b37 b38 (neg2 b83) b40
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b18 : ¬ v 18 := u4x0 h.g4.c401 (neg2 b20) (neg2 b34) (neg2 b36)
  exact u5x5 (d8903 v h) b18 b58 (neg2 b266) b199 b42

theorem d14759 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 30 ∨ v 24 ∨ ¬ v 68 ∨ v 29 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 272 ∨ v 269 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b311 : ¬ v 311 := u3x0 h.g49.c6850 (neg2 b220) b24
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  have b270 : ¬ v 270 := u3x0 h.g45.c6509 (neg2 b176) b30
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  have b7 : v 7 := u3x2 h.g53.c7245 (neg2 b359) (neg2 b204)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  exact u3x3 h.g46.c6540 (neg2 b274) (neg2 b163) b5

theorem d14760 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 24 ∨ ¬ v 68 ∨ ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b220 : ¬ v 220 := u12x0 (d14759 v h) b30 b24 (neg2 b68) b29 (neg2 b19) (neg2 b20) b272 b269 (neg2 b74) b17 (neg2 b225)
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b266 : ¬ v 266 := u3x0 h.g45.c6478 (neg2 b184) b24
  have b310 : ¬ v 310 := u3x0 h.g49.c6842 (neg2 b184) b24
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b271 : ¬ v 271 := u3x0 h.g46.c6517 (neg2 b212) b30
  have b18 : v 18 := u3x2 h.g54.c7301 (neg2 b366) (neg2 b158)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  exact u3x3 h.g45.c6506 (neg2 b270) (neg2 b158) b26

theorem d14761 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 22 ∨ v 24 ∨ ¬ v 74 ∨ v 312 ∨ v 309 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6478 (neg2 b184) b24
  have b310 : ¬ v 310 := u3x0 h.g49.c6842 (neg2 b184) b24
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  exact u2x2 h.g49.c6843 (neg2 b311) b212

theorem d14762 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 107 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b37 : ¬ v 37 := u7x0 (d14752 v h) (neg2 b27) (neg2 b110) (neg2 b76) (neg2 b74) b17 (neg2 b225)
  have b19 : v 19 := u7x0 (d14758 v h) b37 (neg2 b78) (neg2 b76) (neg2 b74) b17 (neg2 b225)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b24 : ¬ v 24 := u4x1 h.g4.c382 (neg2 b19) (neg2 b27) (neg2 b32)
  have b30 : v 30 := u9x0 (d14760 v h) b24 (neg2 b68) (neg2 b19) (neg2 b27) (neg2 b76) (neg2 b74) b17 (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c380 (neg2 b19) (neg2 b27) (neg2 b30)
  have b184 : ¬ v 184 := u7x0 (d14761 v h) b22 b24 (neg2 b74) b312 b309 b265
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b311 : ¬ v 311 := u3x0 h.g49.c6850 (neg2 b220) b24
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  exact u2x2 h.g49.c6835 (neg2 b310) b176

theorem d14764 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 271 ∨ ¬ v 20 ∨ ¬ v 267 := by
  apply Classical.byContradiction
  intro rejected
  have b343 : v 343 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  have b28 : v 28 := u3x2 h.g52.c7112 (neg2 b343) (neg2 b204)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b31 : v 31 := u3x2 h.g46.c6518 (neg2 b271) (neg2 b216)
  exact u4x4 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b28) (neg2 b31)

theorem d14776 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 168 ∨ ¬ v 163 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b3 : ¬ v 3 := u4x0 h.g3.c282 (neg2 b6) (neg2 b41) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d14777 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 168 ∨ ¬ v 163 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b38 : ¬ v 38 := u9x0 (d14776 v h) (neg2 b41) (neg2 b6) (neg2 b168) (neg2 b163) b76 b75 b17 (neg2 b225)
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d14781 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 38 ∨ ¬ v 57 ∨ v 76 ∨ v 75 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u7x1 (d11394 v h) b75 (neg2 b57) b38 b76 b73 (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d14783 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 307 ∨ v 3 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u4x2 (d8012 v h) (neg2 b225) b17 b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b4 : ¬ v 4 := u6x2 (d10728 v h) (neg2 b225) (neg2 b6) b41 b3 (neg2 b199)
  exact u3x3 h.g48.c6812 (neg2 b307) (neg2 b194) b4

theorem d14786 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 6 ∨ v 41 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u4x2 (d8012 v h) (neg2 b225) b17 b41
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b4 : ¬ v 4 := u6x2 (d10728 v h) (neg2 b225) (neg2 b6) b41 b3 (neg2 b199)
  have b307 : ¬ v 307 := u6x1 (d14783 v h) b41 b3 (neg2 b6) b17 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d14787 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 41 ∨ ¬ v 57 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : v 3 := u5x0 (d14786 v h) (neg2 b6) b41 b17 (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  exact u4x4 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57) (neg2 b62)

theorem d14788 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 57 ∨ v 76 ∨ v 75 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  exact u7x7 (d11394 v h) b75 b62 (neg2 b57) b38 b76 b73 (neg2 b33)

theorem d14789 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ v 73 ∨ v 76 ∨ v 75 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u7x1 (d14781 v h) (neg2 b41) (neg2 b57) b76 b75 (neg2 b33) b73
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b59 : v 59 := u5x0 h.g21.c2917 b73 b62 b75 b76
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d14790 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u6x0 (d14788 v h) (neg2 b57) b76 b75 (neg2 b33) b73
  have b41 : v 41 := u7x1 (d14787 v h) (neg2 b6) (neg2 b57) b76 b75 b17 (neg2 b225)
  exact u6x6 (d14789 v h) (neg2 b41) (neg2 b57) b73 b76 b75 (neg2 b33)

theorem d14791 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 38 ∨ ¬ v 41 ∨ v 76 ∨ v 75 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d14792 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 6 ∨ ¬ v 41 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u5x0 (d14790 v h) b76 b75 b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b163 : v 163 := u4x2 (d8000 v h) (neg2 b225) b49 b17
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  exact u8x8 (d14777 v h) (neg2 b41) (neg2 b6) (neg2 b168) (neg2 b163) b76 b75 b17 (neg2 b225)

theorem d14793 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 41 ∨ v 73 ∨ v 76 ∨ v 75 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u7x1 (d14791 v h) (neg2 b49) (neg2 b41) b76 b75 (neg2 b33) b73
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  exact u4x4 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49) (neg2 b54)

theorem d14794 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u6x0 (d14793 v h) (neg2 b41) b73 b76 b75 (neg2 b33)
  have b163 : v 163 := u4x2 (d8000 v h) (neg2 b225) b49 b17
  have b6 : ¬ v 6 := u7x1 (d14792 v h) b49 (neg2 b41) b76 b75 b17 (neg2 b225)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  exact u4x4 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d14796 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 35 ∨ v 41 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b3 : v 3 := u5x0 (d14786 v h) (neg2 b6) b41 b17 (neg2 b225)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d14797 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 76 ∨ v 75 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d14794 v h) b76 b75 b17 (neg2 b225)
  have b49 : v 49 := u4x3 (d8018 v h) (neg2 b225) b17 b41
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b6 : ¬ v 6 := u5x0 (d14796 v h) (neg2 b35) b41 b17 (neg2 b225)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b3 : ¬ v 3 := u4x0 h.g3.c313 (neg2 b12) (neg2 b49) (neg2 b54)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  exact u2x2 (d7925 v h) (neg2 b69) b3

theorem d14798 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 38 ∨ v 76 ∨ v 75 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b3 : ¬ v 3 := u4x0 h.g3.c257 (neg2 b12) (neg2 b33) (neg2 b38)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  exact u2x2 (d7925 v h) (neg2 b69) b3

theorem d14799 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : ¬ v 76 := u5x0 (d14762 v h) b107 (neg2 b74) b17 (neg2 b225)
  have b41 : ¬ v 41 := u5x0 (d14794 v h) b76 b75 b17 (neg2 b225)
  have b49 : v 49 := u4x3 (d8018 v h) (neg2 b225) b17 b41
  have b35 : ¬ v 35 := u5x0 (d14797 v h) b76 b75 b17 (neg2 b225)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  have b6 : v 6 := u6x0 (d14798 v h) (neg2 b38) b76 b75 (neg2 b33) b73
  have b3 : v 3 := u5x0 (d14786 v h) (neg2 b6) b41 b17 (neg2 b225)
  exact u4x4 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d14800 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 57 ∨ ¬ v 96 ∨ v 80 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b95 : ¬ v 95 := u5x3 h.g21.c2920 b59 b73 b62 b76
  have b63 : v 63 := u5x3 h.g21.c2924 b59 b73 b62 (neg2 b96)
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b8 : v 8 := u5x0 h.g11.c1216 b77 b12 b14 b80
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b79 : v 79 := u5x3 h.g21.c2998 b60 b77 b62 b80
  have b167 : ¬ v 167 := u3x0 h.g26.c3555 (neg2 b96) b60
  have b203 : ¬ v 203 := u3x0 h.g29.c3787 (neg2 b96) b60
  have b78 : v 78 := u5x2 h.g16.c2012 b36 b77 b39 (neg2 b84)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b5 : v 5 := u7x6 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196
  have b27 : v 27 := u5x0 h.g14.c1692 b73 (neg2 b78) (neg2 b79) b76
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d14801 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 57 ∨ ¬ v 96 ∨ v 80 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b38 : ¬ v 38 := u12x0 (d14800 v h) (neg2 b3) (neg2 b6) (neg2 b57) (neg2 b96) b80 (neg2 b84) b76 (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b8 : v 8 := u5x0 h.g11.c1216 b77 b12 b14 b80
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b78 : v 78 := u5x2 h.g21.c2987 b60 b77 b63 (neg2 b96)
  have b167 : ¬ v 167 := u3x0 h.g26.c3555 (neg2 b96) b60
  have b203 : ¬ v 203 := u3x0 h.g29.c3787 (neg2 b96) b60
  have b79 : v 79 := u5x3 h.g17.c2023 b36 b77 b38 b80
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b5 : v 5 := u7x6 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196
  have b27 : v 27 := u5x0 h.g14.c1692 b73 (neg2 b78) (neg2 b79) b76
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d14802 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 47 ∨ ¬ v 18 ∨ v 72 ∨ v 69 ∨ ¬ v 20 ∨ v 77 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  exact u4x4 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42) (neg2 b44)

theorem d14803 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 18 ∨ v 72 ∨ ¬ v 41 ∨ v 69 ∨ ¬ v 57 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 96 ∨ v 80 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b46 : v 46 := u8x0 (d14802 v h) b47 (neg2 b18) b72 b69 (neg2 b20) b77 b80
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b58 : v 58 := u5x0 h.g20.c2843 b69 b62 b63 (neg2 b96)
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d14804 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 39 ∨ ¬ v 18 ∨ v 69 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d14805 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b75 : v 75 := u4x0 (d14799 v h) (neg2 b74) b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b3 : ¬ v 3 := u11x0 (d14801 v h) (neg2 b6) (neg2 b57) (neg2 b96) b80 (neg2 b84) b76 (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b41 : v 41 := u5x2 (d14786 v h) b3 (neg2 b6) b17 (neg2 b225)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b18 : v 18 := u5x0 h.g12.c1367 b69 (neg2 b74) (neg2 b75) b72
  have b39 : ¬ v 39 := u11x0 (d14803 v h) (neg2 b18) b72 (neg2 b41) b69 (neg2 b57) (neg2 b20) b77 (neg2 b96) b80 (neg2 b33)
  have b38 : v 38 := u7x0 (d14804 v h) b39 (neg2 b18) b69 (neg2 b20) b77 (neg2 b84)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : v 47 := u8x1 (d14802 v h) b46 (neg2 b18) b72 b69 (neg2 b20) b77 b80
  have b63 : ¬ v 63 := u4x3 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57)
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b58 : v 58 := u5x0 h.g20.c2843 b69 b62 b63 (neg2 b96)
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d14806 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b6 : ¬ v 6 := u4x0 (d14805 v h) (neg2 b74) b17 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b75 : v 75 := u4x0 (d14799 v h) (neg2 b74) b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b18 : v 18 := u5x0 h.g12.c1367 b69 (neg2 b74) (neg2 b75) b72
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u4x3 (d7994 v h) (neg2 b225) b17 b163
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b338 : ¬ v 338 := u3x0 h.g51.c7073 (neg2 b176) b22
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14807 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 57 ∨ ¬ v 20 ∨ ¬ v 96 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 74 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b71 : ¬ v 71 := u5x3 h.g10.c1123 b6 b73 (neg2 b70) b76
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b38 : v 38 := u7x0 (d14804 v h) b39 (neg2 b18) b69 (neg2 b20) b77 (neg2 b84)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b58 : v 58 := u5x0 h.g20.c2837 b69 b62 b71 (neg2 b96)
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d14808 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 63 ∨ ¬ v 18 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 96 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b61 : ¬ v 61 := u4x3 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  exact u5x5 h.g21.c2897 b58 b61 b62 b63 (neg2 b96)

theorem d14809 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 3 ∨ ¬ v 57 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 96 ∨ ¬ v 84 ∨ ¬ v 21 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b62 : v 62 := u7x0 (d14808 v h) b63 (neg2 b18) (neg2 b20) b77 (neg2 b96) (neg2 b21)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u5x5 h.g16.c1922 b34 b37 b38 b39 (neg2 b84)

theorem d14810 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 57 ∨ ¬ v 20 ∨ ¬ v 96 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 21 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b14 : ¬ v 14 := u10x0 (d14809 v h) (neg2 b18) (neg2 b3) (neg2 b57) (neg2 b20) b77 (neg2 b96) (neg2 b84) (neg2 b21) (neg2 b33)
  have b12 : v 12 := u5x2 h.g10.c1135 b6 b73 b14 b76
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b63 : v 63 := u7x1 (d14808 v h) b62 (neg2 b18) (neg2 b20) b77 (neg2 b96) (neg2 b21)
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u5x5 h.g16.c1922 b34 b37 b38 b39 (neg2 b84)

theorem d14811 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 38 ∨ v 18 ∨ v 123 ∨ v 195 ∨ v 159 ∨ ¬ v 57 ∨ ¬ v 20 ∨ ¬ v 96 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 21 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b34 : v 34 := u5x0 h.g16.c1922 b37 b38 b39 (neg2 b84)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g35.c4449 b18 b127 b163 b199 b58

theorem d14812 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 18 ∨ v 123 ∨ v 195 ∨ v 159 ∨ v 231 ∨ ¬ v 3 ∨ ¬ v 96 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 33 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b21 : v 21 := u5x1 (d12084 v h) (neg2 b75) b17 (neg2 b74) b1
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b39 : v 39 := u16x0 (d14811 v h) b38 b18 b123 b195 b159 (neg2 b57) (neg2 b20) (neg2 b96) (neg2 b84) b76 (neg2 b21) (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2924 b73 b62 b63 (neg2 b96)
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u13x13 (d11256 v h) b19 b231 b195 b233 b197 b17 b162 b198 b234 b160 (neg2 b74) (neg2 b75) b159

theorem d14813 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b75 : v 75 := u4x0 (d14799 v h) (neg2 b74) b17 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b21 : v 21 := u5x1 (d12084 v h) (neg2 b75) b17 (neg2 b74) b1
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b6 : ¬ v 6 := u4x0 (d14805 v h) (neg2 b74) b17 (neg2 b225)
  have b3 : v 3 := u4x0 (d14806 v h) (neg2 b74) b17 (neg2 b225)
  have b69 : v 69 := u11x0 (d14807 v h) (neg2 b3) b6 (neg2 b57) (neg2 b20) (neg2 b96) (neg2 b84) b76 (neg2 b74) (neg2 b33) b73
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b18 : ¬ v 18 := u11x0 (d14810 v h) (neg2 b3) b6 (neg2 b57) (neg2 b20) (neg2 b96) (neg2 b84) b76 (neg2 b21) (neg2 b33) b73
  have b12 : ¬ v 12 := u12x0 (d14812 v h) b18 b123 b195 b159 b231 (neg2 b3) (neg2 b96) (neg2 b75) (neg2 b74) (neg2 b33) b17
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b38 : v 38 := u16x1 (d14811 v h) b39 b18 b123 b195 b159 (neg2 b57) (neg2 b20) (neg2 b96) (neg2 b84) b76 (neg2 b21) (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2924 b73 b62 b63 (neg2 b96)
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u13x13 (d11256 v h) b19 b231 b195 b233 b197 b17 b162 b198 b234 b160 (neg2 b74) (neg2 b75) b159

theorem d14814 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 6 ∨ v 35 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d14815 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 57 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b114 : v 114 := u5x2 (d11743 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d14816 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 76 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 33 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d14817 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u7x0 (d14816 v h) b76 (neg2 b57) (neg2 b3) b74 (neg2 b33) b73
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  exact u4x4 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57) (neg2 b63)

theorem d14818 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u4x0 (d14815 v h) (neg2 b57) b17 (neg2 b225)
  exact u6x6 (d14817 v h) b76 (neg2 b57) b73 (neg2 b3) b74 (neg2 b33)

theorem d14819 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 59 ∨ v 14 ∨ v 35 ∨ ¬ v 6 ∨ v 25 ∨ v 76 ∨ v 57 ∨ v 74 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  have b160 : ¬ v 160 := u3x0 h.g26.c3506 (neg2 b94) b59
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b87 : ¬ v 87 := u7x0 (d12471 v h) (neg2 b8) (neg2 b6) (neg2 b107) b78 b80 b77
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b5 : v 5 := u7x6 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b13 : v 13 := u5x3 h.g10.c1008 b7 b9 b78 b80
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b37 : ¬ v 37 := u4x0 h.g8.c696 (neg2 b39) (neg2 b61) (neg2 b63)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b206 : v 206 := u9x1 (d10768 v h) (neg2 b84) b170 b242 b241 b205 b169 b136 b37
  exact u2x2 h.g29.c3797 (neg2 b206) b91

theorem d14820 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b222 : ¬ v 222 := u10x0 (d14819 v h) b59 b14 b35 (neg2 b6) b25 b76 b57 b74 b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b2 : v 2 := u7x6 (d9841 v h) (neg2 b107) b93 b58 b59 b155 b18
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b7 : v 7 := u5x0 h.g10.c954 b77 b78 b13 b80
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d14821 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 59 ∨ v 14 ∨ ¬ v 6 ∨ v 25 ∨ v 76 ∨ v 57 ∨ v 115 ∨ v 74 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b79 : v 79 := u5x3 h.g21.c2980 b60 b77 b78 b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b7 : v 7 := u5x0 h.g10.c951 b77 b78 (neg2 b67) b80
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d14822 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 76 ∨ v 18 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b59 : v 59 := u7x0 (d14820 v h) (neg2 b6) b76 b18 (neg2 b3) b17 (neg2 b225)
  have b224 : ¬ v 224 := u10x0 (d14821 v h) (neg2 b59) b14 (neg2 b6) b25 b76 b57 b115 b74 b73
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b87 : ¬ v 87 := u7x0 (d12471 v h) (neg2 b8) (neg2 b6) (neg2 b107) b78 b80 b77
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b201 : ¬ v 201 := u3x0 h.g29.c3771 (neg2 b94) b60
  have b165 : ¬ v 165 := u3x0 h.g26.c3539 (neg2 b94) b60
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b7 : v 7 := u9x8 (d12698 v h) b36 (neg2 b84) b202 b166 b201 b165 b25 b57
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u3x3 (d13988 v h) b5 b106 (neg2 b67)

theorem d14823 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 59 ∨ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b2 : v 2 := u6x0 (d14628 v h) (neg2 b21) b6 (neg2 b67) b265 (neg2 b225)
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d14824 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 35 ∨ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b222 : ¬ v 222 := u7x0 (d14823 v h) (neg2 b59) b6 b76 b57 b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b2 : v 2 := u6x0 (d14628 v h) (neg2 b21) b6 (neg2 b67) b265 (neg2 b225)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d14825 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 35 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  exact u4x4 (d8021 v h) b168 b204 b25 (neg2 b225)

theorem d14826 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 59 ∨ v 39 ∨ ¬ v 35 ∨ v 160 ∨ v 196 ∨ v 25 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b36 : v 36 := u5x0 h.g17.c2020 b77 (neg2 b82) b39 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b5 : ¬ v 5 := u7x0 (d14825 v h) b8 (neg2 b36) (neg2 b34) (neg2 b35) b25 (neg2 b225)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 (d7994 v h) (neg2 b225) b17 b163 b199

theorem d14827 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 235 ∨ ¬ v 58 ∨ ¬ v 63 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u5x3 h.g9.c873 b5 b73 b74 b76
  have b2 : ¬ v 2 := u4x0 h.g2.c180 (neg2 b13) (neg2 b58) (neg2 b63)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d14828 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 18 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d14822 v h) b76 b18 (neg2 b3) b17 (neg2 b225)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b59 : ¬ v 59 := u7x0 (d14824 v h) (neg2 b35) b6 b76 b57 b17 (neg2 b225)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b224 : ¬ v 224 := u10x0 (d14826 v h) b59 b39 (neg2 b35) b160 b196 b25 (neg2 b3) b17 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b4 : ¬ v 4 := u4x0 h.g4.c348 (neg2 b14) (neg2 b58) (neg2 b63)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b36 : v 36 := u5x0 h.g16.c2012 b77 b78 b39 (neg2 b84)
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b5 : v 5 := u8x0 (d14827 v h) b235 (neg2 b58) (neg2 b63) b76 b18 b17 (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b34 : ¬ v 34 := u7x3 (d14825 v h) (neg2 b5) b8 (neg2 b36) (neg2 b35) b25 (neg2 b225)
  have b13 : v 13 := u5x3 h.g10.c1008 b7 b9 b78 b80
  have b38 : v 38 := u5x2 h.g16.c1922 b34 b37 b39 (neg2 b84)
  have b2 : ¬ v 2 := u4x0 h.g2.c180 (neg2 b13) (neg2 b58) (neg2 b63)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  exact u5x5 h.g9.c858 b2 b9 b11 b71 b72

theorem d14829 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b114 : v 114 := u5x2 (d11743 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  exact u2x2 h.g30.c3897 (neg2 b222) b94

theorem d14830 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b76 : ¬ v 76 := u4x0 (d14829 v h) b57 b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b18 : v 18 := u5x1 (d14828 v h) b76 (neg2 b3) b17 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b7 : v 7 := u5x0 h.g10.c951 b77 b78 (neg2 b67) b80
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  exact u3x3 h.g51.c7014 (neg2 b331) (neg2 b208) b9

theorem d14831 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b76 : ¬ v 76 := u4x0 (d14829 v h) b57 b17 (neg2 b225)
  have b18 : v 18 := u5x1 (d14828 v h) b76 (neg2 b3) b17 (neg2 b225)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b222 : ¬ v 222 := u4x0 (d14830 v h) (neg2 b3) b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b23 : ¬ v 23 := u4x1 h.g4.c404 (neg2 b18) (neg2 b34) (neg2 b39)
  have b189 : ¬ v 189 := u5x0 (d13832 v h) b340 b17 b23 (neg2 b75)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b6 : v 6 := u5x0 h.g10.c1117 b73 b74 b14 b76
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b13 : v 13 := u5x3 h.g10.c1008 b7 b9 b78 b80
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b60 : ¬ v 60 := u4x2 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b61)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b153 : v 153 := u5x2 h.g38.c4910 b7 b36 b189 b60
  have b49 : ¬ v 49 := u4x2 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b55)
  exact u4x4 (d8009 v h) b17 (neg2 b153) b49 (neg2 b225)

theorem d14832 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b57 : ¬ v 57 := u4x0 (d14818 v h) (neg2 b3) b17 (neg2 b225)
  have b76 : ¬ v 76 := u4x0 (d14829 v h) b57 b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b18 : v 18 := u5x1 (d14828 v h) b76 (neg2 b3) b17 (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b222 : ¬ v 222 := u4x0 (d14830 v h) (neg2 b3) b17 (neg2 b225)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c404 (neg2 b18) (neg2 b34) (neg2 b39)
  have b6 : v 6 := u5x0 h.g10.c1117 b73 b74 b14 b76
  have b59 : ¬ v 59 := u10x1 (d14821 v h) (neg2 b224) b14 (neg2 b6) b25 b76 b57 b115 b74 b73
  have b189 : ¬ v 189 := u5x0 (d13832 v h) b340 b17 b23 (neg2 b75)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u4x0 (d14831 v h) (neg2 b3) b17 (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u5x4 (d14127 v h) b59 b57 b35 b5
  have b153 : v 153 := u5x2 h.g36.c4666 b5 b35 b189 b59
  exact u5x5 h.g33.c4213 b17 b127 (neg2 b153) b199 (neg2 b225)

theorem d14833 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 78 ∨ v 5 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g30.c3915 (neg2 b224) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b41 : v 41 := u5x2 (d14786 v h) b3 (neg2 b6) b17 (neg2 b225)
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b303 : v 303 := u5x3 h.g48.c6793 (neg2 b66) b301 b302 b304
  have b199 : ¬ v 199 := u3x1 h.g48.c6780 (neg2 b303) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b39 : ¬ v 39 := u11x0 (d14803 v h) (neg2 b18) b72 (neg2 b41) b69 (neg2 b57) (neg2 b20) b77 (neg2 b96) b80 (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1931 b73 b74 b39 (neg2 b84)
  have b38 : v 38 := u7x0 (d14804 v h) b39 (neg2 b18) b69 (neg2 b20) b77 (neg2 b84)
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d14834 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u4x3 (d7994 v h) (neg2 b225) b17 b163
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  exact u4x4 (d14555 v h) (neg2 b225) b307 b275 b3

theorem d14835 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b6 : v 6 := u4x0 (d14834 v h) b5 b17 (neg2 b225)
  have b78 : v 78 := u5x1 (d14833 v h) (neg2 b6) b5 b17 (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b14 : ¬ v 14 := u4x1 h.g3.c248 (neg2 b10) (neg2 b29) (neg2 b31)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b216 : ¬ v 216 := u3x1 h.g48.c6816 (neg2 b307) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14836 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 212 ∨ ¬ v 6 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 316 ∨ v 313 ∨ v 269 ∨ v 77 ∨ v 80 ∨ v 76 ∨ v 261 ∨ v 74 ∨ v 265 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b315 : v 315 := u5x3 h.g49.c6892 (neg2 b78) b313 b314 b316
  have b199 : ¬ v 199 := u3x1 h.g49.c6879 (neg2 b315) b27
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b23 : ¬ v 23 := u4x1 h.g4.c376 (neg2 b18) (neg2 b26) (neg2 b31)
  have b28 : v 28 := u3x2 h.g49.c6880 (neg2 b315) (neg2 b204)
  have b22 : ¬ v 22 := u4x1 h.g4.c375 (neg2 b18) (neg2 b26) (neg2 b30)
  have b20 : v 20 := u5x0 h.g13.c1460 b77 b22 b23 b80
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26) (neg2 b28)

theorem d14837 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 6 ∨ ¬ v 78 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b5 : v 5 := u3x0 (d14835 v h) b17 (neg2 b225)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b27 : v 27 := u15x0 (d14836 v h) (neg2 b212) (neg2 b6) (neg2 b78) (neg2 b5) b316 b313 b269 b77 b80 b76 b261 b74 b265 b73
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d14838 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 78 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b307 : ¬ v 307 := u5x0 (d14837 v h) (neg2 b6) (neg2 b78) b17 (neg2 b225)
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u3x0 (d14562 v h) (neg2 b306) b261
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b270 : ¬ v 270 := u3x0 h.g45.c6509 (neg2 b176) b30
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u3x3 h.g45.c6515 (neg2 b271) (neg2 b199) b27

theorem d14839 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b5 : v 5 := u3x0 (d14835 v h) b17 (neg2 b225)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b6 : ¬ v 6 := u4x0 (d14838 v h) (neg2 b78) b17 (neg2 b225)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u4x3 (d7994 v h) (neg2 b225) b17 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b31 : ¬ v 31 := u4x3 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26)
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  have b29 : v 29 := u5x1 h.g14.c1587 b25 (neg2 b78) b31 b68
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b67 : ¬ v 67 := u6x3 (d14628 v h) b2 (neg2 b21) b6 b265 (neg2 b225)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d14840 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u4x3 (d7994 v h) (neg2 b225) b17 b163
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b78 : ¬ v 78 := u3x0 (d14839 v h) b17 (neg2 b225)
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b5 : v 5 := u3x0 (d14835 v h) b17 (neg2 b225)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b67 : ¬ v 67 := u6x3 (d14628 v h) b2 (neg2 b21) b6 b265 (neg2 b225)
  have b29 : v 29 := u5x1 h.g14.c1593 b25 b30 (neg2 b79) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d14841 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u3x0 (d14839 v h) b17 (neg2 b225)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b26 : ¬ v 26 := u4x0 (d14840 v h) b6 b17 (neg2 b225)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u4x4 (d14764 v h) (neg2 b343) (neg2 b271) (neg2 b20) (neg2 b267)

theorem d14842 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b33 : v 33 := u3x0 (d14748 v h) b17 (neg2 b225)
  have b74 : ¬ v 74 := u3x0 (d14813 v h) b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b3 : ¬ v 3 := u3x0 (d14832 v h) b17 (neg2 b225)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u3x0 (d14835 v h) b17 (neg2 b225)
  have b78 : ¬ v 78 := u3x0 (d14839 v h) b17 (neg2 b225)
  have b6 : v 6 := u3x0 (d14841 v h) b17 (neg2 b225)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b41 : v 41 := u5x2 (d14786 v h) b3 (neg2 b6) b17 (neg2 b225)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b59 : v 59 := u5x0 h.g21.c2906 b73 b74 b63 (neg2 b96)
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d14844 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 96 ∨ v 80 ∨ v 78 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b63 : v 63 := u5x3 h.g21.c2987 b60 b77 b78 (neg2 b96)
  exact u4x4 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57) (neg2 b63)

theorem d14845 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 96 ∨ ¬ v 84 ∨ v 78 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b36 : v 36 := u5x0 h.g16.c2012 b77 b78 b39 (neg2 b84)
  have b60 : v 60 := u5x0 h.g21.c2987 b77 b78 b63 (neg2 b96)
  exact u4x4 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57) (neg2 b60)

theorem d14846 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b20 : ¬ v 20 := u8x0 (d14844 v h) (neg2 b57) (neg2 b33) (neg2 b96) b80 b78 b77 (neg2 b17)
  have b23 : ¬ v 23 := u8x0 (d14845 v h) (neg2 b57) (neg2 b33) (neg2 b96) (neg2 b84) b78 b77 (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d14847 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 29 ∨ v 62 ∨ v 38 ∨ v 74 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 84 ∨ v 80 ∨ ¬ v 26 ∨ v 69 ∨ v 77 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b71 : v 71 := u5x3 h.g20.c2837 b58 b69 b62 (neg2 b96)
  have b35 : v 35 := u5x0 h.g16.c1985 b37 b74 b39 (neg2 b84)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d14848 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 62 ∨ v 38 ∨ v 74 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 72 ∨ ¬ v 84 ∨ v 80 ∨ ¬ v 26 ∨ v 69 ∨ v 77 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b39 : v 39 := u14x0 (d14847 v h) (neg2 b29) b62 b38 b74 (neg2 b96) (neg2 b33) (neg2 b57) (neg2 b84) b80 (neg2 b26) b69 b77 (neg2 b6)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b59 : v 59 := u5x0 h.g21.c2978 b61 b62 b63 (neg2 b96)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d14849 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 20 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 80 ∨ ¬ v 78 ∨ v 69 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b74 : ¬ v 74 := u5x2 h.g13.c1451 b20 b77 b23 b80
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b29 : ¬ v 29 := u14x0 (d14848 v h) b62 b38 b74 (neg2 b96) (neg2 b33) (neg2 b57) b72 (neg2 b84) b80 (neg2 b26) b69 b77 (neg2 b6)
  have b79 : ¬ v 79 := u5x3 h.g14.c1584 b25 b29 (neg2 b78) b68
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b60 : v 60 := u5x0 h.g21.c2998 b77 b62 b79 b80
  exact u4x4 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57) (neg2 b60)

theorem d14850 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 84 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  exact u4x4 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57) (neg2 b60)

theorem d14851 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 29 ∨ v 22 ∨ v 39 ∨ ¬ v 33 ∨ v 72 ∨ ¬ v 84 ∨ v 80 ∨ ¬ v 26 ∨ v 69 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b71 : v 71 := u5x3 h.g12.c1373 b18 b69 b22 b72
  have b35 : v 35 := u5x0 h.g16.c1985 b37 b74 b39 (neg2 b84)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d14852 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 80 ∨ ¬ v 78 ∨ v 69 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b23 : v 23 := u14x0 (d14849 v h) b20 (neg2 b96) (neg2 b33) (neg2 b57) b72 b68 (neg2 b84) b80 (neg2 b78) b69 b25 (neg2 b6) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b22 : ¬ v 22 := u8x0 (d14850 v h) (neg2 b23) (neg2 b96) (neg2 b33) (neg2 b57) (neg2 b84) b77 (neg2 b17)
  have b79 : v 79 := u5x3 h.g13.c1454 b20 b77 b22 b80
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b38 : v 38 := u13x0 (d14851 v h) (neg2 b29) b22 b39 (neg2 b33) b72 (neg2 b84) b80 (neg2 b26) b69 b77 (neg2 b6) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b60 : v 60 := u5x0 h.g21.c3005 b77 b62 b63 (neg2 b96)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b71 : v 71 := u5x3 h.g12.c1373 b18 b69 b22 b72
  have b59 : v 59 := u5x0 h.g21.c2978 b61 b62 b63 (neg2 b96)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d14853 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 84 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b38 : v 38 := u5x2 h.g17.c2030 b36 b77 b39 (neg2 b84)
  have b62 : v 62 := u5x2 h.g21.c3004 b60 b77 b63 b80
  exact u4x4 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57) (neg2 b62)

theorem d14854 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 23 ∨ v 167 ∨ v 239 ∨ ¬ v 20 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 72 ∨ v 80 ∨ ¬ v 78 ∨ v 153 ∨ v 69 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b79 : v 79 := u5x3 h.g21.c2998 b60 b77 b62 b80
  have b95 : ¬ v 95 := u5x3 h.g21.c3001 b60 b77 b62 b80
  have b18 : v 18 := u5x0 h.g12.c1379 b69 b22 b23 b72
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b71 : v 71 := u5x3 h.g20.c2837 b58 b69 b62 (neg2 b96)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b204 : ¬ v 204 := u5x3 h.g38.c4913 b7 b36 b153 b60
  exact u10x10 (d12972 v h) (neg2 b78) b28 b167 b239 b204 b166 b238 b236 b164 b132

theorem d14855 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 116 ∨ v 80 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u13x0 (d14852 v h) (neg2 b96) (neg2 b33) (neg2 b57) b72 b68 (neg2 b84) b80 (neg2 b78) b69 b25 (neg2 b6) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b23 : ¬ v 23 := u8x0 (d14853 v h) (neg2 b20) (neg2 b33) (neg2 b57) (neg2 b84) b80 b77 (neg2 b17)
  have b38 : ¬ v 38 := u17x0 (d14854 v h) b23 b167 b239 (neg2 b20) (neg2 b96) (neg2 b33) (neg2 b57) b72 b80 (neg2 b78) b153 b69 b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b39 : v 39 := u5x3 h.g17.c2030 b36 b77 b38 (neg2 b84)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c3004 b60 b77 b63 b80
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b18 : v 18 := u5x0 h.g12.c1379 b69 b22 b23 b72
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b41 : ¬ v 41 := u11x3 (d14803 v h) (neg2 b39) (neg2 b18) b72 b69 (neg2 b57) (neg2 b20) b77 (neg2 b96) b80 (neg2 b33)
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b7 : v 7 := u5x0 h.g38.c4910 b36 b153 b189 b60
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d14856 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 79 ∨ ¬ v 95 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b62 : v 62 := u5x2 h.g21.c3001 b60 b77 (neg2 b95) b80
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  exact u4x4 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57) (neg2 b62)

theorem d14857 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 116 ∨ v 80 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b96 : ¬ v 96 := u10x0 (d14855 v h) (neg2 b33) (neg2 b57) (neg2 b116) b80 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b79 : ¬ v 79 := u3x1 h.g30.c3909 (neg2 b223) b25
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b36 : ¬ v 36 := u8x0 (d14856 v h) b79 (neg2 b95) (neg2 b33) (neg2 b57) b80 b77 (neg2 b17)
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b20 : ¬ v 20 := u4x1 h.g5.c479 (neg2 b17) (neg2 b57) (neg2 b60)
  exact u5x5 h.g13.c1454 b20 b77 b22 b79 b80

theorem d14858 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 116 ∨ v 80 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b291 : ¬ v 291 := u3x0 h.g47.c6678 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b79 : ¬ v 79 := u3x1 h.g30.c3909 (neg2 b223) b25
  have b71 : ¬ v 71 := u3x1 h.g30.c3907 (neg2 b223) b3
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b27 : ¬ v 27 := u4x2 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b34 : ¬ v 34 := u8x1 (d12581 v h) b68 (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b204 : ¬ v 204 := u10x9 (d10548 v h) b36 b289 b373 b345 b317 b319 b375 b347 b291
  have b240 : ¬ v 240 := u5x4 h.g38.c4909 b7 b36 b153 b189
  have b43 : v 43 := u5x2 h.g37.c4790 b27 b132 b204 b240
  have b46 : v 46 := u5x2 h.g42.c5687 b30 b132 (neg2 b212) b240
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d14859 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 80 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b33 : v 33 := u8x0 (d14858 v h) (neg2 b116) b80 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b57 : ¬ v 57 := u9x1 (d14857 v h) (neg2 b33) (neg2 b116) b80 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b79 : ¬ v 79 := u3x1 h.g30.c3909 (neg2 b223) b25
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b27 : ¬ v 27 := u4x2 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g4.c355 (neg2 b8) (neg2 b10) (neg2 b61)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b94 : ¬ v 94 := u5x2 h.g20.c2830 b58 b69 (neg2 b95) b72
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b36 : v 36 := u5x1 h.g38.c4910 b7 b153 b189 b60
  have b204 : ¬ v 204 := u8x0 (d9069 v h) b60 b94 b383 b355 b382 b354 b93
  have b44 : ¬ v 44 := u4x3 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41)
  have b43 : v 43 := u5x2 h.g37.c4792 b27 b132 b204 b59
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d14860 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d14861 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d14862 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 80 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u7x0 (d14859 v h) b80 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b68 : ¬ v 68 := u5x4 (d14339 v h) (neg2 b225) b306 b3 b2
  have b29 : v 29 := u5x1 h.g14.c1590 b25 b30 b67 b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d14863 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u7x0 (d14859 v h) b80 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b43 : ¬ v 43 := u7x0 (d14860 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b27 : ¬ v 27 := u7x0 (d14862 v h) b80 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b51 : v 51 := u5x3 h.g37.c4798 b27 b132 b43 b59
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d14864 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 315 ∨ ¬ v 307 ∨ ¬ v 11 ∨ v 27 ∨ v 43 ∨ v 132 ∨ ¬ v 29 ∨ v 79 ∨ v 67 ∨ v 3 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b315 : v 315 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b204 : v 204 := u5x3 h.g37.c4792 b27 b132 b43 b59
  have b51 : v 51 := u5x3 h.g37.c4798 b27 b132 b43 b59
  have b28 : v 28 := u3x2 h.g49.c6880 (neg2 b315) (neg2 b204)
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b28) (neg2 b29)
  have b56 : v 56 := u5x4 h.g20.c2675 b52 b77 b54 b79
  have b16 : v 16 := u5x4 h.g10.c1104 b3 b10 b12 b67
  exact u4x4 h.g3.c326 (neg2 b6) (neg2 b16) (neg2 b51) (neg2 b56)

theorem d14865 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 234 ∨ v 162 ∨ v 27 ∨ v 43 ∨ v 132 ∨ ¬ v 33 ∨ ¬ v 95 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 115 ∨ ¬ v 78 ∨ v 308 ∨ v 3 ∨ v 316 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b315 : v 315 := u5x3 h.g49.c6892 (neg2 b78) b313 b314 b316
  have b199 : ¬ v 199 := u3x1 h.g49.c6879 (neg2 b315) b27
  have b59 : v 59 := u14x0 (d14864 v h) (neg2 b315) (neg2 b307) (neg2 b11) b27 b43 b132 (neg2 b29) b79 b67 b3 b77 (neg2 b5) (neg2 b6)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b64 : v 64 := u5x4 h.g21.c3003 b60 b77 b62 (neg2 b95)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g44.c6289 b24 b40 b163 b199 b235

theorem d14866 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 11 ∨ v 198 ∨ v 160 ∨ v 196 ∨ v 234 ∨ v 162 ∨ v 106 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 115 ∨ ¬ v 70 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b15 : v 15 := u5x4 h.g10.c968 b7 b77 b11 b79
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b64 : ¬ v 64 := u4x3 h.g2.c186 (neg2 b5) (neg2 b15) (neg2 b59)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b62 : v 62 := u5x2 h.g21.c3000 b60 b77 b79 b64
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d14867 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 43 ∨ v 132 ∨ v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b80 : v 80 := u6x0 (d14863 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b11 : ¬ v 11 := u19x0 (d14865 v h) b234 b162 b27 b43 b132 (neg2 b33) (neg2 b95) (neg2 b29) b67 (neg2 b115) (neg2 b78) b308 b3 b316 b25 (neg2 b5) (neg2 b6) (neg2 b17)
  have b59 : ¬ v 59 := u16x0 (d14866 v h) b11 b198 b160 b196 b234 b162 b106 (neg2 b57) (neg2 b33) (neg2 b115) (neg2 b70) b25 (neg2 b5) (neg2 b6) (neg2 b17)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b204 : v 204 := u5x3 h.g37.c4792 b27 b132 b43 b59
  have b110 : v 110 := u7x3 (d12988 v h) b107 b114 b106 b116 b25 (neg2 b5)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b68 : ¬ v 68 := u5x4 h.g10.c967 b7 b77 b11 b79
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b176 : ¬ v 176 := u3x1 h.g46.c6542 (neg2 b274) b11
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d14868 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  exact u5x5 (d14339 v h) (neg2 b225) b306 b3 b2 (neg2 b68)

theorem d14869 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 67 ∨ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b2 : v 2 := u4x2 (d14365 v h) (neg2 b225) b15 (neg2 b68)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d14870 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 41 ∨ v 198 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 234 ∨ v 162 ∨ v 106 ∨ v 126 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 95 ∨ ¬ v 83 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b59 : ¬ v 59 := u4x3 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b125 : ¬ v 125 := u3x0 h.g24.c3282 (neg2 b95) b59
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d14871 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : v 78 := u6x0 (d14846 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b80 : v 80 := u6x0 (d14863 v h) b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b27 : ¬ v 27 := u8x0 (d14868 v h) (neg2 b29) b67 (neg2 b26) b3 (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b10 : v 10 := u6x0 (d14869 v h) b67 b3 (neg2 b5) (neg2 b6) (neg2 b225)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b43 : ¬ v 43 := u15x0 (d14870 v h) (neg2 b41) b198 b160 b124 b196 b234 b162 b106 b126 (neg2 b57) (neg2 b33) (neg2 b95) (neg2 b83) (neg2 b17)
  have b132 : v 132 := u8x2 (d14867 v h) b27 b43 b3 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  exact u4x4 (d8021 v h) b168 b204 b25 (neg2 b225)

theorem d14872 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 27 ∨ v 43 ∨ v 51 ∨ ¬ v 80 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u5x5 h.g38.c4852 b27 b35 b43 b51 b59

theorem d14873 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 78 ∨ ¬ v 7 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  exact u5x5 h.g16.c2010 b36 b77 b78 (neg2 b83) b40

theorem d14874 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 83 ∨ ¬ v 82 ∨ v 224 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d14876 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 82 ∨ v 110 ∨ v 27 ∨ v 43 ∨ v 51 ∨ ¬ v 204 ∨ v 168 ∨ ¬ v 158 ∨ v 305 ∨ ¬ v 7 ∨ ¬ v 3 ∨ v 109 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b59 : v 59 := u5x4 h.g38.c4852 b27 b35 b43 b51
  have b240 : v 240 := u5x4 h.g38.c4832 b27 b35 b168 b51
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  exact u3x3 h.g48.c6804 (neg2 b306) (neg2 b158) b4

theorem d14877 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 43 ∨ ¬ v 132 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b204 : v 204 := u4x1 (d8021 v h) b168 b25 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b78 : ¬ v 78 := u9x0 (d14872 v h) b27 b43 b51 (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b115 : ¬ v 115 := u6x0 (d14873 v h) b78 (neg2 b7) b25 (neg2 b5) (neg2 b6)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b35 : v 35 := u15x0 (d14876 v h) (neg2 b82) b110 b27 b43 b51 (neg2 b204) b168 (neg2 b158) b305 (neg2 b7) (neg2 b3) b109 (neg2 b5) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b34 : v 34 := u7x0 (d14630 v h) (neg2 b158) b346 b318 b374 b33 (neg2 b225)
  have b79 : ¬ v 79 := u3x1 h.g30.c3909 (neg2 b223) b25
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b70 : ¬ v 70 := u7x4 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b5) b78
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  exact u2x2 (d12720 v h) b101 b70

theorem d14878 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 204 ∨ ¬ v 49 ∨ v 261 ∨ ¬ v 7 ∨ ¬ v 80 ∨ ¬ v 3 ∨ v 316 ∨ v 372 ∨ v 344 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b370 : v 370 := u5x2 h.g55.c7356 (neg2 b80) b369 b371 b372
  have b184 : v 184 := u2x1 h.g54.c7332 (neg2 b370)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  have b56 : ¬ v 56 := u4x3 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49)
  have b314 : ¬ v 314 := u3x0 h.g49.c6875 (neg2 b184) b32
  have b342 : ¬ v 342 := u3x0 h.g52.c7107 (neg2 b184) b32
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b52 : v 52 := u5x0 h.g20.c2657 b77 b78 b79 b56
  have b20 : v 20 := u5x0 h.g13.c1438 b77 b78 b79 b24
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d14879 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b204 : v 204 := u4x1 (d8021 v h) b168 b25 (neg2 b225)
  have b27 : ¬ v 27 := u17x0 (d14878 v h) (neg2 b204) (neg2 b49) b261 (neg2 b7) (neg2 b80) (neg2 b3) b316 b372 b344 b369 b341 b313 b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b43 : v 43 := u8x1 (d14877 v h) b27 (neg2 b132) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d14880 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 204 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d14881 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 43 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b303 : ¬ v 303 := u3x0 h.g48.c6781 (neg2 b204) b7
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b8 : ¬ v 8 := u4x1 h.g3.c294 (neg2 b6) (neg2 b43) (neg2 b44)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b235 : ¬ v 235 := u5x4 h.g37.c4779 b27 b132 b168 b51
  have b59 : v 59 := u5x4 h.g37.c4780 b27 b132 b168 b51
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b158 : ¬ v 158 := u6x5 (d9168 v h) b58 b356 b328 b384 b57
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u5x1 h.g38.c4940 b8 b158 (neg2 b204) b60
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b18 : v 18 := u5x0 h.g35.c4492 (neg2 b122) b42 b199 b235
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b180 : ¬ v 180 := u4x0 (d14722 v h) (neg2 b18) (neg2 b274) (neg2 b266)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b26 : v 26 := u5x0 h.g36.c4563 (neg2 b122) b168 b50 b58
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  exact u5x5 h.g13.c1573 b25 b29 b66 b67 (neg2 b80)

theorem d14882 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b359 : ¬ v 359 := u3x0 h.g53.c7245 (neg2 b204) b7
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b303 : ¬ v 303 := u3x0 h.g48.c6781 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b27 : v 27 := u7x0 (d14881 v h) (neg2 b43) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b370 : v 370 := u5x2 h.g55.c7356 (neg2 b80) b369 b371 b372
  have b29 : v 29 := u3x2 h.g54.c7337 (neg2 b370) (neg2 b172)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b330 : ¬ v 330 := u3x0 h.g51.c7006 (neg2 b172) b9
  have b358 : ¬ v 358 := u3x0 h.g53.c7238 (neg2 b172) b9
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14883 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 366 ∨ v 282 ∨ v 338 ∨ v 310 ∨ ¬ v 266 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 122 ∨ ¬ v 274 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 204 ∨ v 132 ∨ ¬ v 80 ∨ v 372 ∨ v 369 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inl z))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b20 : ¬ v 20 := u4x0 h.g5.c439 (neg2 b21) (neg2 b44) (neg2 b45)
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b370 : v 370 := u5x2 h.g55.c7356 (neg2 b80) b369 b371 b372
  have b184 : v 184 := u2x1 h.g54.c7332 (neg2 b370)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b48 : ¬ v 48 := u4x3 h.g5.c445 (neg2 b21) (neg2 b24) (neg2 b45)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b240 : v 240 := u5x4 h.g45.c6340 b32 b132 b48 b56
  exact u15x15 (d10170 v h) (neg2 b240) b366 b338 b282 b365 b337 b309 b281 b310 b35 b283 b367 b311 b339 b20

theorem d14884 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 311 ∨ v 283 ∨ v 367 ∨ v 339 ∨ v 20 ∨ ¬ v 41 ∨ v 366 ∨ v 282 ∨ v 338 ∨ v 310 ∨ ¬ v 266 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 122 ∨ ¬ v 274 ∨ v 281 ∨ ¬ v 27 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b240 : v 240 := u5x4 h.g45.c6340 b32 b132 b48 b56
  exact u15x15 (d10170 v h) (neg2 b240) b366 b338 b282 b365 b337 b309 b281 b310 b35 b283 b367 b311 b339 b20

theorem d14885 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 365 ∨ ¬ v 28 ∨ v 311 ∨ v 283 ∨ v 367 ∨ v 339 ∨ v 8 ∨ v 366 ∨ v 282 ∨ v 338 ∨ v 310 ∨ v 194 ∨ ¬ v 266 ∨ v 51 ∨ ¬ v 172 ∨ v 281 ∨ v 10 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b230 : ¬ v 230 := u15x0 (d9130 v h) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5242 b10 (neg2 b172) b194 b230
  exact u4x4 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36) (neg2 b37)

theorem d14886 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 66 ∨ ¬ v 274 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g53.c7238 (neg2 b172) b9
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b359 : ¬ v 359 := u3x0 h.g53.c7245 (neg2 b204) b7
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b35 : ¬ v 35 := u8x0 (d12482 v h) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b45 : ¬ v 45 := u20x0 (d14883 v h) b366 b282 b338 b310 (neg2 b266) b35 (neg2 b49) (neg2 b122) (neg2 b274) (neg2 b29) (neg2 b27) (neg2 b44) (neg2 b204) b132 (neg2 b80) b372 b369 (neg2 b5) (neg2 b17)
  have b41 : v 41 := u5x0 h.g17.c2141 b45 b66 b67 b68
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b52 : ¬ v 52 := u4x3 h.g8.c703 (neg2 b41) (neg2 b44) (neg2 b49)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b184 : ¬ v 184 := u21x0 (d14884 v h) b311 b283 b367 b339 b20 (neg2 b41) b366 b282 b338 b310 (neg2 b266) b35 (neg2 b49) (neg2 b122) (neg2 b274) b281 (neg2 b27) b132 (neg2 b5) (neg2 b17)
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b371 : v 371 := u5x3 h.g55.c7356 (neg2 b80) b369 b370 b372
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  have b28 : v 28 := u3x2 h.g54.c7344 (neg2 b371) (neg2 b204)
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b18 : v 18 := u19x0 (d14885 v h) b365 (neg2 b28) b311 b283 b367 b339 b8 b366 b282 b338 b310 b194 (neg2 b266) b51 (neg2 b172) b281 b10 (neg2 b29)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b240 : v 240 := u5x4 h.g36.c4552 b26 b132 b42 b50
  exact u8x8 (d9623 v h) (neg2 b122) b352 b296 b324 b380 b52 (neg2 b240) b50

theorem d14887 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 274 ∨ v 10 ∨ ¬ v 27 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 316 ∨ v 372 ∨ v 344 ∨ v 369 ∨ v 341 ∨ v 313 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b370 : v 370 := u5x2 h.g55.c7356 (neg2 b80) b369 b371 b372
  have b184 : v 184 := u2x1 h.g54.c7332 (neg2 b370)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6875 (neg2 b184) b32
  have b342 : ¬ v 342 := u3x0 h.g52.c7107 (neg2 b184) b32
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g12.c1248 b8 b10 b78 b79 b16

theorem d14888 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b7 : ¬ v 7 := u14x0 (d14887 v h) (neg2 b274) b10 (neg2 b27) (neg2 b204) (neg2 b80) b316 b372 b344 b369 b341 b313 (neg2 b5) (neg2 b6)
  have b303 : ¬ v 303 := u3x0 h.g48.c6781 (neg2 b204) b7
  have b66 : v 66 := u13x1 (d14886 v h) b7 (neg2 b274) (neg2 b29) b67 (neg2 b27) (neg2 b44) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  exact u5x5 h.g48.c6793 (neg2 b66) b301 b302 b303 b304

theorem d14891 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 16 ∨ ¬ v 266 ∨ v 343 ∨ v 8 ∨ v 116 ∨ ¬ v 3 ∨ v 344 ∨ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b180 : v 180 := u2x1 h.g52.c7100 (neg2 b342)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b14 : v 14 := u5x3 h.g11.c1200 b8 b77 b78 b16
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d14892 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 27 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b370 : v 370 := u5x2 h.g55.c7356 (neg2 b80) b369 b371 b372
  have b184 : v 184 := u2x1 h.g54.c7332 (neg2 b370)
  have b168 : ¬ v 168 := u3x1 h.g54.c7336 (neg2 b370) b28
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b261 : v 261 := u17x3 (d14878 v h) (neg2 b27) (neg2 b204) (neg2 b49) (neg2 b7) (neg2 b80) (neg2 b3) b316 b372 b344 b369 b341 b313 b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b79 : ¬ v 79 := u10x0 (d14891 v h) b16 (neg2 b266) b343 b8 b116 (neg2 b3) b344 b25 (neg2 b17)
  have b78 : v 78 := u5x2 h.g11.c1194 b8 b77 b79 b16
  have b12 : v 12 := u5x2 h.g11.c1212 b8 b77 b79 b16
  have b314 : v 314 := u5x2 h.g49.c6892 (neg2 b78) b313 b315 b316
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b176 : v 176 := u2x1 h.g49.c6868 (neg2 b314)
  exact u3x3 h.g54.c7338 (neg2 b370) (neg2 b176) b30

theorem d14893 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b7 : ¬ v 7 := u8x0 (d14892 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b303 : ¬ v 303 := u3x0 h.g48.c6781 (neg2 b204) b7
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b29 : ¬ v 29 := u11x1 (d14888 v h) (neg2 b274) b67 (neg2 b27) (neg2 b44) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b302 : v 302 := u5x2 h.g48.c6793 (neg2 b66) b301 b303 b304
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b176 : v 176 := u2x1 h.g48.c6769 (neg2 b302)
  exact u3x3 h.g46.c6542 (neg2 b274) (neg2 b176) b11

theorem d14894 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b7 : ¬ v 7 := u8x0 (d14892 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b67 : v 67 := u9x0 (d14893 v h) (neg2 b27) (neg2 b44) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b330 : v 330 := u5x2 h.g51.c7025 (neg2 b67) b329 b331 b332
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b180 : v 180 := u2x1 h.g50.c7001 (neg2 b330)
  have b261 : v 261 := u3x2 (d12740 v h) (neg2 b330) (neg2 b274)
  have b9 : v 9 := u3x2 h.g51.c7006 (neg2 b330) (neg2 b172)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b13 : v 13 := u3x2 h.g46.c6543 (neg2 b274) (neg2 b180)
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  exact u4x4 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21) (neg2 b23)

theorem d14895 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 80 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b114 : v 114 := u4x2 (d7748 v h) b1 b116 (neg2 b67)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b33 : v 33 := u3x2 h.g30.c3902 (neg2 b222) (neg2 b82)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d14896 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 274 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b168 : v 168 := u4x0 (d8027 v h) b25 b49 (neg2 b225)
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b7 : v 7 := u3x2 h.g46.c6541 (neg2 b274) (neg2 b168)
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d14897 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 79 ∨ v 78 ∨ ¬ v 59 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b64 : v 64 := u5x4 h.g21.c2982 b60 b77 b78 b79
  exact u4x4 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59) (neg2 b64)

theorem d14898 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 77 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u7x0 (d14897 v h) b79 b78 (neg2 b59) b77 (neg2 b5) (neg2 b6)
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b64 : ¬ v 64 := u4x3 h.g2.c186 (neg2 b5) (neg2 b15) (neg2 b59)
  have b8 : v 8 := u5x0 h.g11.c1194 b77 b78 b79 b16
  have b60 : v 60 := u5x0 h.g21.c2982 b77 b78 b79 b64
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d14899 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 57 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  exact u2x2 h.g30.c3897 (neg2 b222) b94

theorem d14900 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 27 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u6x0 (d14882 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b79 : ¬ v 79 := u5x0 (d14899 v h) b57 (neg2 b80) b25 (neg2 b225)
  have b78 : ¬ v 78 := u9x0 (d14872 v h) b27 b43 b51 (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  exact u6x6 (d14898 v h) b79 b78 (neg2 b6) (neg2 b59) b77 (neg2 b5)

theorem d14901 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b274 : ¬ v 274 := u6x1 (d14896 v h) (neg2 b51) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b168 : v 168 := u4x0 (d8027 v h) b25 b49 (neg2 b225)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d14902 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ v 267 ∨ ¬ v 271 ∨ ¬ v 49 ∨ v 168 ∨ ¬ v 172 ∨ v 44 ∨ ¬ v 27 ∨ ¬ v 204 ∨ v 43 ∨ v 132 ∨ ¬ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : ¬ v 261 := u3x2 (d12734 v h) (neg2 b271) b266
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b240 : v 240 := u5x4 h.g41.c5347 b29 b132 b168 b53
  exact u7x7 (d9105 v h) b44 (neg2 b204) b320 b348 b376 b292 (neg2 b240)

theorem d14903 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 91 ∨ v 87 ∨ v 292 ∨ v 281 ∨ v 53 ∨ v 282 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 49 ∨ v 44 ∨ v 51 ∨ ¬ v 204 ∨ v 43 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b125 : ¬ v 125 := u3x0 h.g24.c3281 (neg2 b91) b51
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b244 : ¬ v 244 := u3x1 h.g53.c7196 (neg2 b353) b53
  have b235 : ¬ v 235 := u3x1 h.g53.c7194 (neg2 b353) b51
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b294 : ¬ v 294 := u2x0 h.g47.c6702 b244
  have b36 : v 36 := u5x1 h.g39.c5091 b20 b44 (neg2 b204) b235
  have b127 : v 127 := u5x1 h.g39.c5037 b20 b44 (neg2 b204) b235
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b33 : ¬ v 33 := u4x0 h.g7.c647 (neg2 b36) (neg2 b49) (neg2 b52)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  exact u3x3 h.g24.c3288 (neg2 b126) (neg2 b88) b43

theorem d14904 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 261 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b14 : v 14 := u3x2 h.g45.c6436 (neg2 b261) (neg2 b144)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d14905 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 351 ∨ v 292 ∨ v 281 ∨ v 53 ∨ v 352 ∨ v 282 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 49 ∨ v 44 ∨ v 51 ∨ ¬ v 204 ∨ v 43 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b202 : v 202 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g29.c3778 (neg2 b202) b44
  have b91 : v 91 := u2x1 h.g29.c3772 (neg2 b202)
  have b353 : ¬ v 353 := u15x0 (d14903 v h) (neg2 b91) b87 b292 b281 b53 b282 b20 (neg2 b52) (neg2 b49) b44 b51 (neg2 b204) b43 b19
  exact u4x4 h.g53.c7199 (neg2 b91) b351 b352 b353

theorem d14906 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 28 ∨ v 348 ∨ v 10 ∨ ¬ v 266 ∨ v 311 ∨ v 283 ∨ v 367 ∨ v 339 ∨ v 8 ∨ v 194 ∨ ¬ v 49 ∨ v 26 ∨ v 168 ∨ ¬ v 172 ∨ v 377 ∨ v 293 ∨ v 321 ∨ v 349 ∨ v 44 ∨ v 51 ∨ v 43 ∨ v 132 ∨ v 19 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b29 : v 29 := u5x0 h.g41.c5356 b132 (neg2 b172) b53 b240
  have b50 : v 50 := u5x3 h.g35.c4534 b26 b132 b168 b240
  have b18 : v 18 := u19x0 (d14885 v h) b365 (neg2 b28) b311 b283 b367 b339 b8 b366 b282 b338 b310 b194 (neg2 b266) b51 (neg2 b172) b281 b10 (neg2 b29)
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d14907 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 348 ∨ v 337 ∨ v 10 ∨ ¬ v 266 ∨ v 8 ∨ v 20 ∨ v 194 ∨ ¬ v 49 ∨ v 26 ∨ v 168 ∨ ¬ v 172 ∨ v 44 ∨ v 51 ∨ ¬ v 204 ∨ v 43 ∨ v 132 ∨ ¬ v 80 ∨ v 19 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b203 : v 203 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b28 : v 28 := u3x2 h.g29.c3784 (neg2 b203) (neg2 b80)
  have b76 : ¬ v 76 := u3x1 h.g29.c3783 (neg2 b203) b20
  have b88 : ¬ v 88 := u3x1 h.g29.c3786 (neg2 b203) b44
  have b127 : ¬ v 127 := u25x0 (d14906 v h) (neg2 b28) b348 b10 (neg2 b266) b311 b283 b367 b339 b8 b194 (neg2 b49) b26 b168 (neg2 b172) b377 b293 b321 b349 b44 b51 b43 b132 b19 (neg2 b17)
  have b235 : v 235 := u5x4 h.g39.c5037 b20 b127 b44 (neg2 b204)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b86 : ¬ v 86 := u5x2 h.g18.c2258 b43 b73 b75 b76
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d14908 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 101 ∨ ¬ v 90 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  exact u5x5 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b90) (neg2 b5)

theorem d14909 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b51 : ¬ v 51 := u6x0 (d14901 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : v 27 := u7x1 (d14900 v h) b51 (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u8x0 (d14892 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b359 : ¬ v 359 := u3x0 h.g53.c7245 (neg2 b204) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b44 : ¬ v 44 := u8x1 (d14894 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b67 : ¬ v 67 := u6x0 (d14895 v h) (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u6x0 (d14882 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b20 : ¬ v 20 := u4x1 h.g5.c451 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c311 (neg2 b3) (neg2 b49) (neg2 b52)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b266 : v 266 := u13x0 (d14902 v h) b267 (neg2 b271) (neg2 b49) b168 (neg2 b172) b44 (neg2 b27) (neg2 b204) b43 b132 (neg2 b3) (neg2 b6)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b144 : ¬ v 144 := u4x0 (d14904 v h) (neg2 b261) (neg2 b5) (neg2 b6)
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b202 : ¬ v 202 := u15x0 (d14905 v h) b351 b292 b281 b53 b352 b282 b20 (neg2 b52) (neg2 b49) b44 b51 (neg2 b204) b43 b19
  have b203 : ¬ v 203 := u20x0 (d14907 v h) b348 b337 b10 (neg2 b266) b8 b20 b194 (neg2 b49) b26 b168 (neg2 b172) b44 b51 (neg2 b204) b43 b132 (neg2 b80) b19 (neg2 b17)
  have b201 : v 201 := u5x2 h.g29.c3788 (neg2 b204) b200 b202 b203
  have b90 : v 90 := u2x1 h.g29.c3764 (neg2 b201)
  have b66 : ¬ v 66 := u3x1 h.g29.c3765 (neg2 b201) b7
  have b70 : ¬ v 70 := u3x1 h.g29.c3766 (neg2 b201) b8
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b50 : ¬ v 50 := u6x0 (d14908 v h) (neg2 b101) (neg2 b90) (neg2 b49) (neg2 b5) (neg2 b17)
  have b358 : ¬ v 358 := u3x0 h.g53.c7238 (neg2 b172) b9
  have b240 : v 240 := u5x4 h.g35.c4534 b26 b132 b168 b50
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b127 : v 127 := u5x1 h.g39.c5038 b20 b44 (neg2 b204) (neg2 b240)
  have b35 : v 35 := u12x4 (d10172 v h) b19 b282 (neg2 b240) b310 (neg2 b163) b283 b367 b311 b339 b20 (neg2 b127)
  exact u8x8 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)

theorem d14910 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 52 ∨ ¬ v 271 ∨ ¬ v 49 ∨ ¬ v 274 ∨ v 7 ∨ ¬ v 27 ∨ v 51 ∨ ¬ v 204 ∨ v 67 ∨ ¬ v 80 ∨ ¬ v 3 ∨ v 372 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b90 : v 90 := u2x1 h.g29.c3764 (neg2 b201)
  have b66 : ¬ v 66 := u3x1 h.g29.c3765 (neg2 b201) b7
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b110 : ¬ v 110 := u3x0 h.g22.c3174 (neg2 b90) b52
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b8 : v 8 := u3x2 h.g29.c3766 (neg2 b201) (neg2 b70)
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b370 : v 370 := u5x2 h.g55.c7356 (neg2 b80) b369 b371 b372
  have b230 : ¬ v 230 := u15x0 (d9130 v h) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51
  have b240 : ¬ v 240 := u15x0 (d8971 v h) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281
  have b184 : v 184 := u2x1 h.g54.c7332 (neg2 b370)
  have b37 : v 37 := u5x1 h.g40.c5242 b10 (neg2 b172) b194 b230
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  exact u5x5 h.g45.c6376 b32 b40 b168 b56 b240

theorem d14911 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 50 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b51 : ¬ v 51 := u6x0 (d14901 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : v 27 := u7x1 (d14900 v h) b51 (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u8x0 (d14892 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b67 : ¬ v 67 := u6x0 (d14895 v h) (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b83 : ¬ v 83 := u5x1 (d14874 v h) b33 (neg2 b82) b224 (neg2 b225)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  exact u5x5 h.g23.c3258 (neg2 b122) b118 b119 b120 b121

theorem d14912 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 70 ∨ ¬ v 74 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d14913 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 155 ∨ v 119 ∨ v 154 ∨ v 118 ∨ v 26 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d14914 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b51 : ¬ v 51 := u6x0 (d14901 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : v 27 := u7x1 (d14900 v h) b51 (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u8x0 (d14892 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b153 : ¬ v 153 := u4x1 (d8590 v h) b1 b276 b275
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b101 : v 101 := u8x0 (d14911 v h) (neg2 b50) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b79 : ¬ v 79 := u7x0 (d14913 v h) b155 b119 b154 b118 b26 (neg2 b80)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  exact u5x5 h.g38.c4913 b7 b36 b153 (neg2 b204) b60

theorem d14915 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 74 ∨ ¬ v 36 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d14916 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 201 ∨ v 52 ∨ v 200 ∨ v 51 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b92 : ¬ v 92 := u3x1 h.g23.c3190 (neg2 b112) b52
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d14917 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 112 ∨ ¬ v 36 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b110 : ¬ v 110 := u6x0 (d14915 v h) (neg2 b74) (neg2 b36) (neg2 b80) b25 (neg2 b225)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b57 : v 57 := u5x1 (d14899 v h) (neg2 b79) (neg2 b80) b25 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  exact u4x4 (d12746 v h) b106 (neg2 b101) b109 b110

theorem d14918 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ v 106 ∨ ¬ v 58 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b101 : ¬ v 101 := u3x1 (d12735 v h) b106 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b57 : v 57 := u5x1 (d14899 v h) (neg2 b79) (neg2 b80) b25 (neg2 b225)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b33 : v 33 := u3x2 h.g30.c3902 (neg2 b222) (neg2 b82)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d14919 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b67 : ¬ v 67 := u6x0 (d14895 v h) (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b51 : ¬ v 51 := u6x0 (d14901 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : v 27 := u7x1 (d14900 v h) b51 (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u8x0 (d14892 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u8x1 (d14894 v h) (neg2 b27) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b52 : ¬ v 52 := u7x0 (d14909 v h) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b201 : ¬ v 201 := u17x0 (d14910 v h) b52 (neg2 b271) (neg2 b49) (neg2 b274) b7 (neg2 b27) b51 (neg2 b204) b67 (neg2 b80) (neg2 b3) b372 b25 (neg2 b5) (neg2 b6) (neg2 b17)
  have b50 : ¬ v 50 := u7x0 (d14914 v h) (neg2 b204) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b240 : v 240 := u5x4 h.g35.c4534 b26 b132 b168 b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4535 b26 b132 b168 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b36 : v 36 := u5x1 h.g38.c4930 b7 b44 (neg2 b204) (neg2 b240)
  have b41 : v 41 := u4x0 (d9242 v h) b44 (neg2 b204) (neg2 b240)
  have b112 : ¬ v 112 := u6x0 (d14916 v h) b201 b52 b200 b51 (neg2 b204)
  have b74 : ¬ v 74 := u8x0 (d14917 v h) b112 (neg2 b36) b59 (neg2 b58) (neg2 b80) b25 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b111 : ¬ v 111 := u6x0 (d14918 v h) b106 (neg2 b58) (neg2 b80) b25 (neg2 b225)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b122 : v 122 := u5x1 h.g40.c5188 b10 (neg2 b172) b194 b230
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b42 : v 42 := u8x6 (d9066 v h) (neg2 b122) b44 b293 b377 b349 b321 (neg2 b240)
  exact u4x4 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b57) (neg2 b58)

theorem d14921 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 79 ∨ ¬ v 95 ∨ v 111 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d14922 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 57 ∨ ¬ v 78 ∨ ¬ v 95 ∨ v 106 ∨ ¬ v 270 ∨ ¬ v 80 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d14923 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 106 ∨ v 111 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b204 : ¬ v 204 := u6x0 (d14919 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b168 : v 168 := u5x2 h.g34.c4285 b25 b132 b204 (neg2 b225)
  have b43 : ¬ v 43 := u6x0 (d14882 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b79 : ¬ v 79 := u3x1 h.g30.c3909 (neg2 b223) b25
  have b78 : v 78 := u7x0 (d14921 v h) b79 (neg2 b95) b111 b77 (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b27 : v 27 := u5x0 h.g37.c4792 b132 b43 b204 b59
  have b26 : v 26 := u10x0 (d14922 v h) (neg2 b57) (neg2 b78) (neg2 b95) b106 (neg2 b270) (neg2 b80) (neg2 b5) (neg2 b6) (neg2 b17)
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  exact u5x5 h.g38.c4919 b7 b36 (neg2 b168) b189 b60

theorem d14924 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 111 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b223 : ¬ v 223 := u8x0 (d14923 v h) b106 b111 (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b33 : v 33 := u3x2 h.g30.c3902 (neg2 b222) (neg2 b82)
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d14925 (v : Nat → Prop) (h : Inputs v) : v 111 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : ¬ v 111 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b132 : ¬ v 132 := u6x0 (d14879 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : ¬ v 204 := u6x0 (d14919 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b168 : v 168 := u5x2 h.g34.c4285 b25 b132 b204 (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b67 : ¬ v 67 := u6x0 (d14895 v h) (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u6x0 (d14882 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : v 106 := u7x0 (d14924 v h) b111 (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b70 : ¬ v 70 := u5x1 (d14912 v h) (neg2 b110) (neg2 b74) (neg2 b3) (neg2 b17)
  have b36 : ¬ v 36 := u6x2 (d14915 v h) (neg2 b110) (neg2 b74) (neg2 b80) b25 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b164 : ¬ v 164 := u3x0 h.g26.c3526 (neg2 b69) b8
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b167 : v 167 := u5x4 h.g26.c3556 (neg2 b168) b164 b165 b166
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b72 : ¬ v 72 := u3x1 h.g26.c3550 (neg2 b167) b8
  have b28 : v 28 := u3x2 h.g26.c3552 (neg2 b167) (neg2 b80)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  have b21 : v 21 := u10x8 (d8143 v h) (neg2 b58) (neg2 b122) b72 (neg2 b69) b119 (neg2 b17) (neg2 b74) b121 (neg2 b57)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b28) (neg2 b29)

theorem d14926 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b111 : v 111 := u6x0 (d14925 v h) (neg2 b80) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b57 : v 57 := u5x1 (d14899 v h) (neg2 b79) (neg2 b80) b25 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b58 : ¬ v 58 := u6x2 (d14918 v h) (neg2 b111) b106 (neg2 b80) b25 (neg2 b225)
  have b101 : ¬ v 101 := u3x1 (d12735 v h) b106 (neg2 b111)
  exact u3x3 (d12738 v h) b58 b101 (neg2 b94)

theorem d14927 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 310 ∨ v 312 ∨ v 280 ∨ v 309 ∨ v 18 ∨ ¬ v 27 ∨ v 240 ∨ v 277 ∨ v 132 ∨ v 278 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b12 : v 12 := u3x2 h.g46.c6583 (neg2 b279) (neg2 b212)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  exact u5x5 h.g42.c5687 b30 b132 b46 (neg2 b212) b240

end Cached8101.EightSquare
