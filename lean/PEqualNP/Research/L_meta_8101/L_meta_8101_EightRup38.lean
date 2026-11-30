import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup37

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d19400 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 42 ∨ v 157 ∨ ¬ v 4 ∨ v 156 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ v 41 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b116 : ¬ v 116 := u9x0 (d19399 v h) b45 b37 (neg2 b42) (neg2 b86) b33 (neg2 b34) b66 b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u5x4 h.g17.c2141 b41 b45 b66 b67
  exact u6x6 (d18890 v h) (neg2 b68) b156 b71 b2 b3 (neg2 b70)

theorem d19402 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 10 ∨ v 157 ∨ v 156 ∨ v 2 ∨ v 41 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  exact u6x6 (d18890 v h) (neg2 b68) b156 b71 b2 b3 (neg2 b70)

theorem d19403 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ ¬ v 4 ∨ v 156 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ v 41 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : ¬ v 10 := u11x0 (d19400 v h) (neg2 b42) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b41 b3 (neg2 b70)
  have b116 : v 116 := u8x0 (d19402 v h) b10 b157 b156 b2 b41 b3 (neg2 b70)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d19404 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : ¬ v 2 := u9x0 (d19395 v h) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b156 : ¬ v 156 := u10x0 (d19396 v h) b33 b2 b189 b79 b41 (neg2 b26) b3 b106 b18
  have b4 : v 4 := u10x0 (d19397 v h) b156 (neg2 b34) b2 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b157 : v 157 := u9x0 (d19403 v h) (neg2 b4) b156 b33 (neg2 b34) b2 b41 b3 b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d19405 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 156 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 111 ∨ v 154 ∨ ¬ v 26 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b86 : ¬ v 86 := u9x2 (d19385 v h) b107 (neg2 b42) (neg2 b4) (neg2 b2) b111 (neg2 b26) (neg2 b70) b106
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d19406 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 75 ∨ v 94 ∨ ¬ v 57 ∨ ¬ v 230 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b50 : v 50 := u5x3 h.g35.c4517 b18 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b226 : v 226 := u10x1 (d19375 v h) (neg2 b75) b49 b34 b94 (neg2 b230) (neg2 b189) (neg2 b17) b3 b18
  exact u3x3 h.g31.c3925 (neg2 b226) (neg2 b73) b18

theorem d19407 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 157 ∨ ¬ v 34 ∨ v 228 ∨ v 156 ∨ v 299 ∨ v 94 ∨ ¬ v 2 ∨ ¬ v 230 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 154 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b208 : ¬ v 208 := u5x3 h.g39.c5155 b9 b37 b153 b225
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b300 : ¬ v 300 := u2x0 h.g48.c6752 b208
  have b50 : ¬ v 50 := u4x2 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b53)
  have b93 : ¬ v 93 := u4x1 (d17320 v h) b136 b299 b300
  have b127 : v 127 := u5x1 h.g35.c4463 b18 (neg2 b158) b50 (neg2 b230)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b229 : v 229 := u5x4 (d16901 v h) b94 b226 (neg2 b230) b228
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b76 : ¬ v 76 := u3x1 h.g31.c3949 (neg2 b229) b18
  exact u12x12 (d18919 v h) b154 b157 b156 b27 (neg2 b26) b43 (neg2 b2) (neg2 b5) b76 (neg2 b158) b101 b74

theorem d19408 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b189 : v 189 := u8x0 (d19404 v h) b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b2 : v 2 := u3x1 (d17385 v h) b275 (neg2 b230)
  have b156 : ¬ v 156 := u7x0 (d19377 v h) b58 (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  have b75 : v 75 := u11x0 (d19405 v h) b156 (neg2 b2) (neg2 b42) (neg2 b4) b111 b154 (neg2 b26) (neg2 b158) b74 b18
  have b34 : v 34 := u11x0 (d19406 v h) (neg2 b75) b94 (neg2 b57) (neg2 b230) (neg2 b189) (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b248 : v 248 := u4x0 (d16992 v h) (neg2 b86) b320 b321
  have b10 : ¬ v 10 := u16x0 (d19407 v h) b157 (neg2 b34) b228 b156 b299 b94 (neg2 b2) (neg2 b230) (neg2 b42) (neg2 b4) b154 (neg2 b26) b3 b74 b18
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b12 : ¬ v 12 := u4x3 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4)
  have b176 : v 176 := u5x0 (d16964 v h) b308 b305 b307 (neg2 b70)
  exact u6x6 (d17015 v h) (neg2 b176) b12 (neg2 b71) b335 b336 b333

theorem d19409 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b189 : v 189 := u8x0 (d19404 v h) b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b2 : v 2 := u3x1 (d17385 v h) b275 (neg2 b230)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b156 : ¬ v 156 := u7x0 (d19377 v h) b58 (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  have b75 : v 75 := u11x0 (d19405 v h) b156 (neg2 b2) (neg2 b42) (neg2 b4) b111 b154 (neg2 b26) (neg2 b158) b74 b18
  have b34 : v 34 := u11x0 (d19406 v h) (neg2 b75) b94 (neg2 b57) (neg2 b230) (neg2 b189) (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b157 : v 157 := u8x0 (d19408 v h) b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3678 (neg2 b187) (neg2 b83) b33

theorem d19410 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 4 ∨ v 190 ∨ v 193 ∨ ¬ v 156 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b192 : v 192 := u6x4 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b193
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  exact u3x3 h.g25.c3480 (neg2 b156) (neg2 b91) b50

theorem d19411 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 156 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : v 230 := u10x0 (d19410 v h) b4 b190 b193 (neg2 b156) b41 (neg2 b26) b3 (neg2 b25) (neg2 b70)
  have b307 : v 307 := u5x1 (d18693 v h) b4 (neg2 b230) b3 (neg2 b70)
  have b58 : v 58 := u7x1 (d19377 v h) (neg2 b156) (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  exact u3x3 h.g48.c6812 (neg2 b307) (neg2 b194) b4

theorem d19412 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 27 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  exact u4x4 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42) (neg2 b48)

theorem d19413 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 4 ∨ v 75 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b10 : ¬ v 10 := u9x0 (d19412 v h) b43 (neg2 b42) (neg2 b4) b27 b75 (neg2 b79) (neg2 b26) b74
  have b16 : v 16 := u5x4 h.g11.c1176 b6 b10 (neg2 b70) b75
  have b32 : ¬ v 32 := u4x3 h.g2.c237 (neg2 b4) (neg2 b16) (neg2 b26)
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  have b29 : v 29 := u5x1 h.g15.c1736 b27 b74 b75 b32
  have b45 : v 45 := u5x1 h.g18.c2305 b43 b74 b75 b48
  exact u4x4 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42) (neg2 b45)

theorem d19414 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 4 ∨ v 27 ∨ v 77 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 153 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b80 : ¬ v 80 := u5x4 h.g15.c1738 b27 b29 b74 (neg2 b79)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19415 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b4 : v 4 := u8x0 (d19411 v h) (neg2 b156) (neg2 b2) b41 (neg2 b26) b3 b74 b18
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b10 : ¬ v 10 := u11x0 (d19414 v h) (neg2 b4) b27 b77 b189 (neg2 b2) (neg2 b79) (neg2 b26) b153 (neg2 b70) b74
  have b16 : v 16 := u5x4 h.g11.c1176 b6 b10 (neg2 b70) b75
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  exact u4x4 h.g3.c280 (neg2 b14) (neg2 b16) (neg2 b39) (neg2 b40)

theorem d19416 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 189 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : v 79 := u7x0 (d19409 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b156 : ¬ v 156 := u9x0 (d19415 v h) b189 (neg2 b2) (neg2 b79) b41 (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  exact u11x11 (d19393 v h) b4 (neg2 b157) b34 (neg2 b2) b189 b41 (neg2 b17) (neg2 b26) b3 b74 b18

theorem d19417 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 10 ∨ ¬ v 4 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 153 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u11x11 (d19414 v h) (neg2 b10) (neg2 b4) b27 b77 b189 (neg2 b2) (neg2 b79) (neg2 b26) b153 (neg2 b70) b74

theorem d19418 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 86 ∨ ¬ v 4 ∨ v 124 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 85 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 153 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b107 : v 107 := u10x0 (d19417 v h) (neg2 b10) (neg2 b4) b189 (neg2 b2) (neg2 b79) (neg2 b26) b153 (neg2 b70) b74
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g2.c232 (neg2 b4) (neg2 b26) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b76 : ¬ v 76 := u7x6 (d17516 v h) b19 b5 b160 b124 b196 b106
  have b47 : ¬ v 47 := u12x2 (d18439 v h) (neg2 b2) b85 b87 b43 (neg2 b26) b19 b6 (neg2 b27) b74 b76 b18
  exact u5x5 h.g18.c2318 b43 b45 (neg2 b86) b47 b76

theorem d19419 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 20 ∨ v 30 ∨ v 77 ∨ v 112 ∨ ¬ v 22 ∨ v 10 ∨ v 157 ∨ ¬ v 4 ∨ v 156 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b110 : ¬ v 110 := u5x0 (d19398 v h) (neg2 b42) (neg2 b86) (neg2 b4) (neg2 b70)
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b80 : v 80 := u5x4 h.g18.c2345 b44 b77 (neg2 b86) b47
  exact u4x4 (d7686 v h) b30 (neg2 b79) (neg2 b80) b11

theorem d19420 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 189 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u9x0 (d19416 v h) b189 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : v 79 := u7x0 (d19409 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b156 : ¬ v 156 := u9x0 (d19415 v h) b189 (neg2 b2) (neg2 b79) b41 (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b75 : v 75 := u8x2 (d19413 v h) (neg2 b42) (neg2 b4) (neg2 b2) (neg2 b79) (neg2 b26) (neg2 b70) b74
  have b10 : ¬ v 10 := u13x0 (d19418 v h) (neg2 b86) (neg2 b4) b124 b189 (neg2 b2) (neg2 b79) b85 (neg2 b17) (neg2 b26) b153 b74 b18
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b107 : ¬ v 107 := u11x1 (d19388 v h) b10 (neg2 b4) b34 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b111 : v 111 := u9x5 (d19385 v h) b107 (neg2 b42) (neg2 b86) (neg2 b4) (neg2 b2) (neg2 b26) (neg2 b70) b106
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b76 : v 76 := u12x8 (d18919 v h) b154 b157 b156 b27 (neg2 b26) b43 (neg2 b2) (neg2 b5) (neg2 b158) b101 b74
  have b68 : v 68 := u15x0 (d19419 v h) (neg2 b20) b30 b77 b112 (neg2 b22) b10 b157 (neg2 b4) b156 (neg2 b2) (neg2 b79) b41 b3 b101
  have b11 : v 11 := u5x0 (d12533 v h) b210 b174 b246 (neg2 b68)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  exact u10x10 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124

theorem d19421 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 189 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b157 : v 157 := u9x0 (d19420 v h) b189 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : v 79 := u7x0 (d19409 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b156 : ¬ v 156 := u9x0 (d19415 v h) b189 (neg2 b2) (neg2 b79) b41 (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b4 : v 4 := u9x0 (d19416 v h) b189 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b107 : v 107 := u10x0 (d19417 v h) (neg2 b10) (neg2 b4) b189 (neg2 b2) (neg2 b79) (neg2 b26) b153 (neg2 b70) b74
  have b27 : v 27 := u5x0 h.g15.c1737 b29 b74 (neg2 b79) b76
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b337 : v 337 := u10x1 (d19349 v h) (neg2 b27) (neg2 b75) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  exact u4x4 (d17144 v h) b81 (neg2 b144) b142 b143

theorem d19422 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : v 79 := u7x0 (d19409 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u9x0 (d19415 v h) b189 (neg2 b2) (neg2 b79) b41 (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b4 : v 4 := u9x0 (d19416 v h) b189 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b157 : v 157 := u9x0 (d19420 v h) b189 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b10 : ¬ v 10 := u9x0 (d19421 v h) b189 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b107 : ¬ v 107 := u11x1 (d19388 v h) b10 (neg2 b4) b34 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b32 : ¬ v 32 := u4x3 h.g2.c237 (neg2 b4) (neg2 b16) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b29 : v 29 := u5x1 h.g15.c1739 b27 b74 (neg2 b79) b32
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : ¬ v 37 := u13x1 (d19333 v h) (neg2 b157) b31 (neg2 b2) b34 (neg2 b83) b21 (neg2 b29) b41 (neg2 b26) b3 b74 b18
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d19423 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 34 ∨ v 299 ∨ v 94 ∨ ¬ v 230 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 154 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u8x2 (d19413 v h) (neg2 b42) (neg2 b4) (neg2 b2) (neg2 b79) (neg2 b26) (neg2 b70) b74
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b157 : v 157 := u16x1 (d19407 v h) (neg2 b10) (neg2 b34) b228 b156 b299 b94 (neg2 b2) (neg2 b230) (neg2 b42) (neg2 b4) b154 (neg2 b26) b3 b74 b18
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b208 : ¬ v 208 := u5x3 h.g39.c5155 b9 b37 b153 b225
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b283 : ¬ v 283 := u2x0 h.g46.c6611 b208
  have b27 : v 27 := u5x0 h.g15.c1737 b29 b74 (neg2 b79) b76
  have b73 : ¬ v 73 := u6x4 (d13258 v h) b18 b281 (neg2 b230) b283 (neg2 b158)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  exact u7x7 (d18606 v h) b73 (neg2 b42) b35 (neg2 b34) b43 b74 b76

theorem d19424 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u7x0 (d19409 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : v 189 := u8x0 (d19422 v h) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b75 : v 75 := u8x2 (d19413 v h) (neg2 b42) (neg2 b4) (neg2 b2) (neg2 b79) (neg2 b26) (neg2 b70) b74
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b34 : v 34 := u11x0 (d19406 v h) (neg2 b75) b94 (neg2 b57) (neg2 b230) (neg2 b189) (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b10 : ¬ v 10 := u14x0 (d19423 v h) (neg2 b34) b299 b94 (neg2 b230) (neg2 b42) (neg2 b4) (neg2 b2) (neg2 b79) b154 (neg2 b26) b3 b74 b18
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  exact u2x2 (d16352 v h) (neg2 b68) (neg2 b188)

theorem d19425 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u7x0 (d19424 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b156 : v 156 := u10x1 (d19397 v h) b4 (neg2 b34) b2 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b53 : ¬ v 53 := u8x0 (d19362 v h) b72 (neg2 b46) (neg2 b45) (neg2 b37) (neg2 b34) b71 b69
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  exact u5x5 h.g19.c2565 b50 b53 b54 b71 b72

theorem d19426 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 4 ∨ v 2 ∨ v 41 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d19427 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 4 ∨ v 2 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b156 : ¬ v 156 := u8x0 (d19426 v h) b33 (neg2 b34) (neg2 b4) b2 b41 b3 (neg2 b70)
  have b157 : v 157 := u9x0 (d19403 v h) (neg2 b4) b156 b33 (neg2 b34) b2 b41 b3 b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d19428 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b2 : ¬ v 2 := u7x0 (d19424 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b4 : v 4 := u7x0 (d19425 v h) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u8x0 (d19427 v h) (neg2 b4) b2 b41 (neg2 b26) b3 (neg2 b25) b101
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d19429 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 189 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b48 : v 48 := u5x4 h.g17.c2191 b42 b69 b46 (neg2 b87)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b29 : v 29 := u5x1 h.g15.c1736 b27 b74 b75 b32
  exact u7x7 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)

theorem d19430 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 31 ∨ ¬ v 6 ∨ v 194 ∨ v 230 ∨ ¬ v 154 ∨ ¬ v 10 ∨ v 82 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 153 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b76 : v 76 := u5x4 h.g14.c1686 b27 b73 b74 b31
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b37 : ¬ v 37 := u4x2 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b40)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d19431 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 154 ∨ ¬ v 10 ∨ v 34 ∨ v 189 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b27 : v 27 := u15x0 (d19430 v h) b31 (neg2 b6) b194 b230 (neg2 b154) (neg2 b10) b82 b189 (neg2 b2) (neg2 b41) (neg2 b26) b153 b74 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b336 : v 336 := u14x9 (d15628 v h) (neg2 b26) b46 (neg2 b41) (neg2 b267) b18 b72 (neg2 b25) (neg2 b27) (neg2 b158) b333 b69 (neg2 b6) (neg2 b17)
  have b38 : v 38 := u5x2 h.g15.c1834 b33 b37 b67 b68
  have b66 : v 66 := u5x2 h.g15.c1817 b33 b37 b67 (neg2 b84)
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b12 : ¬ v 12 := u5x3 (d14563 v h) (neg2 b38) (neg2 b35) b5 b3
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b248 : ¬ v 248 := u3x1 h.g51.c7056 (neg2 b336) b12
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  exact u4x4 (d16957 v h) b248 (neg2 b66) b302 b303

theorem d19432 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 27 ∨ v 194 ∨ v 230 ∨ v 122 ∨ ¬ v 72 ∨ v 71 ∨ ¬ v 83 ∨ v 81 ∨ v 73 ∨ ¬ v 85 ∨ ¬ v 10 ∨ v 79 ∨ v 124 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 153 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b35) (neg2 b37)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b77 : ¬ v 77 := u6x0 (d17228 v h) b27 b196 (neg2 b199) b198 b197
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b38 : v 38 := u8x1 (d19361 v h) b77 (neg2 b10) (neg2 b37) (neg2 b83) b80 b79 (neg2 b70)
  have b46 : v 46 := u5x2 h.g17.c2215 b42 (neg2 b85) b71 b48
  exact u4x4 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43) (neg2 b46)

theorem d19433 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 154 ∨ ¬ v 26 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : v 50 := u3x2 h.g25.c3464 (neg2 b154) (neg2 b89)
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d19434 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 89 ∨ v 194 ∨ v 230 ∨ v 122 ∨ ¬ v 72 ∨ ¬ v 75 ∨ v 81 ∨ v 124 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d19435 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 194 ∨ v 230 ∨ v 122 ∨ v 71 ∨ v 67 ∨ ¬ v 83 ∨ v 81 ∨ ¬ v 154 ∨ ¬ v 10 ∨ v 79 ∨ v 82 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b6 : v 6 := u14x0 (d19434 v h) b89 b194 b230 b122 (neg2 b72) (neg2 b75) b81 b124 (neg2 b41) (neg2 b17) (neg2 b26) b74 b18
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b37 : ¬ v 37 := u22x0 (d19432 v h) b27 b194 b230 b122 (neg2 b72) b71 (neg2 b83) b81 b73 (neg2 b85) (neg2 b10) b79 b124 b189 (neg2 b2) (neg2 b41) (neg2 b17) (neg2 b26) b153 b74 b18
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b31 : v 31 := u15x1 (d19430 v h) b27 (neg2 b6) b194 b230 (neg2 b154) (neg2 b10) b82 b189 (neg2 b2) (neg2 b41) (neg2 b26) b153 b74 b18
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b66 : ¬ v 66 := u4x1 (d8473 v h) b13 b23 b5
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  exact u4x4 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d19436 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 33 ∨ v 5 ∨ v 43 ∨ v 19 ∨ v 37 ∨ ¬ v 6 ∨ v 193 ∨ v 229 ∨ v 121 ∨ ¬ v 35 ∨ v 67 ∨ v 157 ∨ v 34 ∨ v 156 ∨ v 4 ∨ ¬ v 2 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b66 : v 66 := u7x1 (d8760 v h) b68 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b38 : v 38 := u5x2 h.g15.c1834 b33 b37 b67 b68
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b12 : ¬ v 12 := u5x3 (d14563 v h) (neg2 b38) (neg2 b35) b5 b3
  have b46 : v 46 := u17x6 (d19000 v h) b4 (neg2 b38) b43 b226 b190 b42 b122 (neg2 b35) b228 b192 b34 b193 b229 (neg2 b158) (neg2 b70) b18
  have b76 : ¬ v 76 := u7x6 (d17516 v h) b19 b5 b160 b124 b196 b106
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b11 : ¬ v 11 := u18x1 (d18755 v h) b4 b12 b229 b121 b228 b120 b194 (neg2 b13) b157 b156 (neg2 b2) b43 b118 b76 (neg2 b158) (neg2 b70) b74
  exact u6x6 (d16827 v h) b22 b18 b11 (neg2 b75) b12 b69

theorem d19437 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ ¬ v 10 ∨ v 79 ∨ v 34 ∨ v 189 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b156 : ¬ v 156 := u9x0 (d19429 v h) b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b116 : ¬ v 116 := u12x0 (d19431 v h) (neg2 b154) (neg2 b10) b34 b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b6 : v 6 := u14x0 (d19434 v h) b89 b194 b230 b122 (neg2 b72) (neg2 b75) b81 b124 (neg2 b41) (neg2 b17) (neg2 b26) b74 b18
  have b27 : v 27 := u19x0 (d19435 v h) b194 b230 b122 b71 b67 (neg2 b83) b81 (neg2 b154) (neg2 b10) b79 b82 b189 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b68 : v 68 := u23x0 (d19436 v h) b33 b5 b43 b19 b37 (neg2 b6) b193 b229 b121 (neg2 b35) b67 b157 b34 b156 b4 (neg2 b2) b42 (neg2 b41) (neg2 b17) b3 b74 b18
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b235 : ¬ v 235 := u5x2 (d17277 v h) (neg2 b85) b43 b233 b234
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d19438 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 34 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  exact u3x3 h.g23.c3211 (neg2 b115) (neg2 b71) b3

theorem d19439 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d19440 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 189 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b156 : ¬ v 156 := u9x0 (d19429 v h) b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b157 : ¬ v 157 := u8x0 (d19438 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b79 : v 79 := u12x2 (d19437 v h) b157 (neg2 b10) b34 b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b116 : ¬ v 116 := u12x0 (d19431 v h) (neg2 b154) (neg2 b10) b34 b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b6 : v 6 := u8x5 (d18650 v h) b230 b42 b34 b122 (neg2 b158) b43 b18
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u6x4 (d17389 v h) b33 (neg2 b72) (neg2 b6) b3 (neg2 b107)
  have b68 : v 68 := u23x0 (d19436 v h) b33 b5 b43 b19 b37 (neg2 b6) b193 b229 b121 (neg2 b35) b67 b157 b34 b156 b4 (neg2 b2) b42 (neg2 b41) (neg2 b17) b3 b74 b18
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b235 : ¬ v 235 := u5x2 (d17277 v h) (neg2 b85) b43 b233 b234
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d19441 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 6 ∨ ¬ v 12 ∨ v 189 ∨ ¬ v 10 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d19442 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ v 189 ∨ ¬ v 10 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b37 : ¬ v 37 := u6x0 (d19441 v h) (neg2 b6) (neg2 b12) b189 (neg2 b10) b153
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b38 : ¬ v 38 := u5x0 (d14563 v h) (neg2 b35) b5 (neg2 b12) b3
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d19443 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u9x0 (d19429 v h) b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : v 34 := u9x0 (d19440 v h) b189 b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b76 : v 76 := u7x0 (d19359 v h) (neg2 b2) (neg2 b26) b74 (neg2 b34) b189 b153
  have b154 : v 154 := u9x4 (d19360 v h) (neg2 b2) (neg2 b34) b156 b189 (neg2 b26) b3 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b6 : ¬ v 6 := u5x0 (d19442 v h) (neg2 b12) b189 (neg2 b10) b3
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b72 : ¬ v 72 := u14x5 (d19434 v h) b6 b89 b194 b230 b122 (neg2 b75) b81 b124 (neg2 b41) (neg2 b17) (neg2 b26) b74 b18
  exact u7x7 (d15870 v h) (neg2 b41) b18 b71 b72 b69 (neg2 b25) (neg2 b17)

theorem d19444 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 34 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  exact u3x3 (d17105 v h) b3 b116 b115

theorem d19445 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 75 ∨ v 34 ∨ ¬ v 189 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g7.c622 (neg2 b33) (neg2 b41) (neg2 b47)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d19446 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 189 ∨ v 4 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u8x0 (d19438 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b156 : ¬ v 156 := u8x0 (d19444 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b72 : v 72 := u10x0 (d19445 v h) (neg2 b75) b34 (neg2 b189) b42 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d19447 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 33 ∨ ¬ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3678 (neg2 b187) (neg2 b83) b33

theorem d19448 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b189 : v 189 := u8x0 (d19443 v h) b4 (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : v 34 := u9x0 (d19446 v h) (neg2 b189) b4 b42 (neg2 b41) (neg2 b17) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d19449 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 111 ∨ v 110 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d19450 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 189 ∨ ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 10 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d19451 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 6 ∨ v 110 ∨ v 8 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  exact u6x6 (d19449 v h) b107 b111 b110 (neg2 b2) (neg2 b26) b106

theorem d19452 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 189 ∨ ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 26 ∨ v 153 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b79 : ¬ v 79 := u10x5 (d19417 v h) b107 (neg2 b10) (neg2 b4) b189 (neg2 b2) (neg2 b26) b153 (neg2 b70) b74
  exact u8x8 (d19386 v h) (neg2 b10) b77 (neg2 b4) (neg2 b2) b189 b79 b153 (neg2 b70)

theorem d19453 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 162 ∨ v 126 ∨ v 234 ∨ v 198 ∨ v 196 ∨ v 124 ∨ ¬ v 2 ∨ v 160 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d19454 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 189 ∨ ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 10 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19455 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u7x0 (d19448 v h) (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : ¬ v 34 := u6x5 (d19315 v h) (neg2 b2) b153 (neg2 b70) (neg2 b4) b189
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b71 : ¬ v 71 := u7x0 (d19451 v h) b6 b110 b8 (neg2 b2) (neg2 b26) b106
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b107 : v 107 := u9x0 (d19452 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) (neg2 b26) b153 (neg2 b70) b74
  have b27 : ¬ v 27 := u13x0 (d19453 v h) b162 b126 b234 b198 b196 b124 (neg2 b2) b160 (neg2 b17) (neg2 b26) (neg2 b25) b106
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b77 : v 77 := u8x1 (d19386 v h) (neg2 b10) (neg2 b4) (neg2 b2) b189 b79 b153 (neg2 b70)
  have b14 : ¬ v 14 := u6x0 (d19454 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b13 : v 13 := u4x1 (d13824 v h) b14 (neg2 b72) (neg2 b70)
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b252 : ¬ v 252 := u5x2 (d17306 v h) (neg2 b77) b31 b251 b250
  have b144 : ¬ v 144 := u5x2 (d17147 v h) (neg2 b77) b31 b142 b143
  have b216 : ¬ v 216 := u5x2 (d17259 v h) (neg2 b77) b31 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d19456 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u7x0 (d19455 v h) (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b4 : v 4 := u7x0 (d19448 v h) (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b75 : ¬ v 75 := u10x1 (d19445 v h) b72 b34 (neg2 b189) b42 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b58 : v 58 := u5x4 h.g35.c4518 b18 b34 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4516 b18 b34 (neg2 b158) b50
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  exact u4x4 (d17273 v h) b93 (neg2 b235) b233 b234

theorem d19457 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u7x0 (d19448 v h) (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b189 : v 189 := u7x0 (d19455 v h) (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b72 : v 72 := u7x0 (d19456 v h) (neg2 b2) (neg2 b17) (neg2 b26) b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b58 : v 58 := u5x4 h.g35.c4518 b18 b34 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4516 b18 b34 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b234 : v 234 := u4x3 (d17273 v h) b93 (neg2 b235) b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b6 : v 6 := u3x2 h.g31.c3981 (neg2 b234) (neg2 b72)
  have b383 : v 383 := u4x3 (d17344 v h) b57 (neg2 b96) b384
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b172 : ¬ v 172 := u3x1 h.g56.c7445 (neg2 b383) b61
  have b274 : v 274 := u4x0 (d16911 v h) b275 b5 (neg2 b235)
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d19458 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 43 ∨ v 193 ∨ v 229 ∨ v 68 ∨ v 72 ∨ ¬ v 5 ∨ v 33 ∨ v 189 ∨ v 4 ∨ v 2 ∨ ¬ v 10 ∨ v 153 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b12 : v 12 := u11x1 (d18428 v h) (neg2 b67) b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d19459 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 72 ∨ v 189 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b37 : v 37 := u14x0 (d19458 v h) (neg2 b43) b193 b229 b68 b72 (neg2 b5) b33 b189 b4 b2 (neg2 b10) b153 (neg2 b70)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d19460 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 189 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : ¬ v 43 := u9x0 (d19459 v h) b72 b189 b4 (neg2 b17) (neg2 b26) b3 b74 b18
  have b6 : v 6 := u5x0 h.g36.c4709 b122 b43 b194 b230
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b14 : v 14 := u5x0 h.g43.c5847 b122 b47 b194 b230
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19461 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 27 ∨ v 75 ∨ ¬ v 87 ∨ v 71 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 69 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : v 76 := u5x4 h.g15.c1734 b27 b29 b74 b75
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g17.c2191 b42 b69 b46 (neg2 b87) b48

theorem d19462 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 194 ∨ v 230 ∨ ¬ v 83 ∨ v 75 ∨ ¬ v 87 ∨ v 71 ∨ ¬ v 5 ∨ v 189 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b29 : v 29 := u11x0 (d19461 v h) b27 b75 (neg2 b87) b71 b42 (neg2 b41) (neg2 b17) b69 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19463 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b72 : v 72 := u8x0 (d19460 v h) b189 b4 (neg2 b17) (neg2 b26) b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : ¬ v 43 := u14x0 (d19462 v h) b194 b230 (neg2 b83) b75 (neg2 b87) b71 (neg2 b5) b189 (neg2 b17) (neg2 b26) b3 b74 b18
  have b6 : v 6 := u5x0 h.g36.c4709 b122 b43 b194 b230
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b37)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d19464 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b189 : v 189 := u7x0 (d19463 v h) b4 (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : v 34 := u9x0 (d19446 v h) (neg2 b189) b4 b42 (neg2 b41) (neg2 b17) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d19465 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 189 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b4 : v 4 := u6x0 (d19464 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b83 : ¬ v 83 := u5x3 h.g15.c1820 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b27 : v 27 := u5x0 h.g15.c1740 b29 b74 b31 b76
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u12x12 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d19466 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b4 : v 4 := u6x0 (d19464 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b71 : ¬ v 71 := u7x0 (d19465 v h) b189 (neg2 b17) (neg2 b26) b3 b74 b18
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  exact u4x4 (d14442 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)

theorem d19467 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 189 ∨ v 2 ∨ v 42 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  exact u5x5 h.g35.c4444 b2 b34 b42 b50 b225

theorem d19468 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19428 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b2 : ¬ v 2 := u6x0 (d19457 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b189 : v 189 := u6x0 (d19466 v h) (neg2 b17) (neg2 b26) b3 b74 b18
  have b71 : ¬ v 71 := u7x0 (d19467 v h) (neg2 b189) b2 b42 (neg2 b26) b3 (neg2 b25)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b50 : v 50 := u5x3 h.g35.c4444 b2 b34 b42 b225
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d19469 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 17 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b339 : v 339 := u6x4 (d17026 v h) (neg2 b230) b18 b337 b338 (neg2 b75)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g5.c418 (neg2 b22) (neg2 b23) (neg2 b38) (neg2 b39)

theorem d19471 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d19468 v h) (neg2 b26) b3 b74 b18
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b235 : ¬ v 235 := u5x1 (d17087 v h) b35 (neg2 b84) b374 b373
  have b50 : ¬ v 50 := u7x1 (d18695 v h) b73 (neg2 b26) (neg2 b2) b27 b76 b74
  exact u5x5 h.g35.c4516 b18 b34 (neg2 b158) b50 b235

theorem d19472 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u6x0 (d19471 v h) (neg2 b2) (neg2 b26) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d19468 v h) (neg2 b26) b3 b74 b18
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u5x0 (d19469 v h) b17 b3 b106 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b43 : ¬ v 43 := u4x2 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b46)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b27 : v 27 := u7x3 (d11318 v h) b74 b43 (neg2 b41) b76 b73 (neg2 b25)
  have b235 : ¬ v 235 := u6x1 (d17021 v h) b19 b337 b338 b339 (neg2 b75)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d19473 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : ¬ v 17 := u5x0 (d19468 v h) (neg2 b26) b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b71 : v 71 := u6x0 (d19472 v h) (neg2 b2) (neg2 b26) b3 b74 b18
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b35 : v 35 := u6x0 (d19471 v h) (neg2 b2) (neg2 b26) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u5x0 (d19469 v h) b17 b3 b106 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b38 : v 38 := u5x2 h.g15.c1835 b33 b37 b67 (neg2 b84)
  have b66 : v 66 := u7x1 (d8760 v h) b68 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b235 : ¬ v 235 := u5x1 (d16961 v h) b5 (neg2 b66) b302 b303
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : v 198 := u5x3 (d17225 v h) b89 b196 (neg2 b199) b197
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d19474 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u5x0 (d19468 v h) (neg2 b26) b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u6x0 (d19472 v h) (neg2 b2) (neg2 b26) b3 b74 b18
  have b6 : ¬ v 6 := u6x0 (d19473 v h) (neg2 b2) (neg2 b26) b3 b74 b18
  exact u4x4 (d17564 v h) b6 (neg2 b71) (neg2 b70) b73

theorem d19484 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ ¬ v 163 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199) b225

theorem d19494 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 35 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4679 b5 b35 (neg2 b163) b51 b225

theorem d19495 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 2 ∨ ¬ v 158 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d19496 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 2 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d19498 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 50 ∨ ¬ v 158 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g35.c4435 b2 b34 (neg2 b158) b50 b225

theorem d19499 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 50 ∨ v 153 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g34.c4426 b2 b34 b153 b50 b225

theorem d19501 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 34 ∨ v 2 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194) b225

theorem d19502 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 34 ∨ v 2 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g35.c4444 b2 b34 b42 b50 b225

theorem d19503 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 34 ∨ v 42 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g35.c4441 b2 b34 b42 (neg2 b194) b225

theorem d19513 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 37 ∨ v 153 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g40.c5158 b9 b37 b153 b53 b225

theorem d19514 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 9 ∨ v 45 ∨ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g40.c5176 b9 b37 b45 b53 b225

theorem d19515 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 45 ∨ v 9 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d19516 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 15 ∨ v 48 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g44.c6145 b15 b40 b48 b189 b225

theorem d19517 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 40 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d19520 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 15 ∨ ¬ v 220 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g44.c6130 b15 b40 b153 (neg2 b220) b225

theorem d19522 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 40 ∨ v 189 ∨ ¬ v 184 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g44.c6136 b15 b40 (neg2 b184) b189 b225

theorem d19527 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 189 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4673 b5 b35 (neg2 b163) b189 b225

theorem d19528 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 51 ∨ v 5 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4670 b5 b35 b153 b51 b225

theorem d19529 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ v 153 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4667 b5 b35 b153 (neg2 b199) b225

theorem d19530 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 43 ∨ v 51 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4688 b5 b35 b43 b51 b225

theorem d19531 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ ¬ v 199 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4685 b5 b35 b43 (neg2 b199) b225

theorem d19532 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 11 ∨ v 153 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g41.c5483 b11 b38 b153 b54 b225

theorem d19533 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 40 ∨ v 153 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g44.c6133 b15 b40 b153 b56 b225

theorem d19534 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 43 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4682 b5 b35 b43 b189 b225

theorem d19535 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d19536 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 39 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19537 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 9 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d19538 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 38 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d19539 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 13 ∨ v 153 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g43.c5808 b13 b39 b153 b55 b225

theorem d19540 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 53 ∨ v 37 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g40.c5167 b9 b37 (neg2 b172) b53 b225

theorem d19541 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 37 ∨ v 9 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g40.c5161 b9 b37 (neg2 b172) b189 b225

theorem d19542 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 45 ∨ v 37 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g40.c5173 b9 b37 b45 (neg2 b208) b225

theorem d19543 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 37 ∨ v 9 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g39.c5155 b9 b37 b153 (neg2 b208) b225

theorem d19563 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 44 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4926 b7 b36 b44 b189 b225

theorem d19564 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ ¬ v 204 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4920 b7 b36 (neg2 b168) (neg2 b204) b225

theorem d19565 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 44 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4929 b7 b36 b44 (neg2 b204) b225

theorem d19566 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ ¬ v 204 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4911 b7 b36 b153 (neg2 b204) b225

theorem d19567 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 39 ∨ v 153 ∨ ¬ v 216 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g43.c5805 b13 b39 b153 (neg2 b216) b225

theorem d19571 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 38 ∨ v 46 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g41.c5495 b11 b38 b46 b189 b225

theorem d19581 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 39 ∨ v 47 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g43.c5820 b13 b39 b47 b189 b225

theorem d19582 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 13 ∨ v 47 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g43.c5826 b13 b39 b47 b55 b225

theorem d19594 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 13 ∨ v 189 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g43.c5811 b13 b39 (neg2 b180) b189 b225

theorem d19597 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 7 ∨ v 153 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4914 b7 b36 b153 b52 b225

theorem d19598 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 7 ∨ v 44 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4932 b7 b36 b44 b52 b225

theorem d19599 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d19600 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 7 ∨ v 189 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u5x5 h.g38.c4917 b7 b36 (neg2 b168) b189 b225

theorem d19602 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 153 ∨ v 189 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u7x7 (d9480 v h) (neg2 b21) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)

theorem d19603 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 9 ∨ ¬ v 21 ∨ v 153 ∨ ¬ v 20 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d19604 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 26 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u7x7 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)

theorem d19605 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u7x7 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)

theorem d19612 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 9 ∨ ¬ v 10 ∨ ¬ v 107 ∨ v 188 ∨ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u8x8 (d16402 v h) b188 (neg2 b107) (neg2 b6) b3 b9 b225 (neg2 b10) b37

theorem d19613 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 16 ∨ v 189 ∨ v 153 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  exact u8x8 (d13048 v h) (neg2 b16) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)

theorem d19631 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 41 ∨ v 76 ∨ v 72 ∨ ¬ v 84 ∨ v 73 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b43 : ¬ v 43 := u7x4 (d15736 v h) b71 b2 (neg2 b5) b42 b72 b69
  have b27 : v 27 := u7x3 (d11318 v h) b74 b43 (neg2 b41) b76 b73 (neg2 b25)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b51 : ¬ v 51 := u7x0 (d18433 v h) b72 b71 (neg2 b5) b69 (neg2 b26) (neg2 b27)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b50 : ¬ v 50 := u4x2 h.g7.c656 (neg2 b34) (neg2 b39) (neg2 b55)
  have b54 : ¬ v 54 := u4x2 h.g8.c726 (neg2 b46) (neg2 b47) (neg2 b55)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d19632 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : ¬ v 17 := u5x0 (d19468 v h) (neg2 b26) b3 b74 b18
  have b41 : v 41 := u5x0 (d19469 v h) b17 b3 b106 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b2 : ¬ v 2 := u5x0 (d19474 v h) (neg2 b26) b3 b74 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b19 : ¬ v 19 := u6x0 (d18020 v h) (neg2 b22) (neg2 b5) (neg2 b21) b153 b189
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b71 : v 71 := u13x0 (d19631 v h) (neg2 b5) (neg2 b34) b2 (neg2 b41) b76 b72 (neg2 b84) b73 (neg2 b26) b69 (neg2 b25) b74
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b13 : ¬ v 13 := u7x2 (d14020 v h) b230 b14 b194 b12 (neg2 b11) b122
  have b251 : v 251 := u4x2 (d17305 v h) b13 (neg2 b252) b250
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  exact u4x4 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57) (neg2 b58)

theorem d19633 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 4 ∨ ¬ v 21 ∨ v 2 ∨ ¬ v 41 ∨ ¬ v 22 ∨ v 76 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 189 ∨ v 73 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b5 : ¬ v 5 := u13x1 (d19631 v h) b71 (neg2 b34) b2 (neg2 b41) b76 b72 (neg2 b84) b73 (neg2 b26) b69 (neg2 b25) b74
  have b45 : ¬ v 45 := u4x2 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b46)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d19634 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : ¬ v 17 := u5x0 (d19468 v h) (neg2 b26) b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b41 : v 41 := u5x0 (d19469 v h) b17 b3 b106 b18
  have b2 : ¬ v 2 := u5x0 (d19474 v h) (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  have b4 : v 4 := u5x0 (d19632 v h) (neg2 b26) b3 b74 b18
  have b71 : v 71 := u17x0 (d19633 v h) (neg2 b4) (neg2 b21) b2 (neg2 b41) (neg2 b22) b76 b72 b68 (neg2 b84) b189 b73 (neg2 b26) b3 (neg2 b25) (neg2 b70) b74
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d19635 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 4 ∨ v 41 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d19636 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 41 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : v 17 := u5x1 (d19469 v h) b41 b3 b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d19637 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 143 ∨ v 215 ∨ v 251 ∨ v 180 ∨ v 250 ∨ v 214 ∨ ¬ v 77 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b144 : ¬ v 144 := u5x2 (d17147 v h) (neg2 b77) b31 b142 b143
  have b252 : ¬ v 252 := u5x2 (d17306 v h) (neg2 b77) b31 b251 b250
  have b216 : ¬ v 216 := u5x2 (d17259 v h) (neg2 b77) b31 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d19638 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 142 ∨ ¬ v 4 ∨ ¬ v 17 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b14 : ¬ v 14 := u6x0 (d19454 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b77 : v 77 := u5x1 h.g11.c1208 b8 (neg2 b70) b14 (neg2 b72)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b73 : v 73 := u5x1 h.g10.c1118 b6 b74 b14 (neg2 b72)
  have b31 : v 31 := u9x0 (d19637 v h) b143 b215 b251 b180 b250 b214 (neg2 b77) b142
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b144 : ¬ v 144 := u5x2 (d17149 v h) b23 (neg2 b73) b142 b143
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d19639 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 19 ∨ v 233 ∨ v 197 ∨ ¬ v 73 ∨ v 196 ∨ v 34 ∨ ¬ v 158 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u5x5 h.g35.c4510 b18 b34 (neg2 b158) b199 b235

theorem d19640 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u5x0 (d19636 v h) b41 b3 b74 b18
  have b34 : ¬ v 34 := u6x5 (d19315 v h) (neg2 b2) b153 (neg2 b70) (neg2 b4) b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b17 : v 17 := u5x1 (d19469 v h) b41 b3 b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b72 : ¬ v 72 := u10x0 (d19638 v h) b142 (neg2 b4) (neg2 b17) (neg2 b2) b189 b3 (neg2 b25) (neg2 b70) b74
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b76 : ¬ v 76 := u9x0 (d19639 v h) b19 b233 b197 (neg2 b73) b196 b34 (neg2 b158) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b75 : v 75 := u8x0 (d18480 v h) (neg2 b4) b43 (neg2 b2) b26 b6 b74 b76
  have b87 : ¬ v 87 := u5x3 h.g18.c2306 b43 b45 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b11 : ¬ v 11 := u6x2 (d18416 v h) b111 b110 (neg2 b22) b112 (neg2 b73)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b80 : ¬ v 80 := u6x0 (d12537 v h) b210 b174 b246 b30 b11
  exact u9x9 (d19365 v h) b157 b156 (neg2 b2) b189 b80 b79 b154 b3 b101

theorem d19641 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u5x1 (d19469 v h) b41 b3 b106 b18
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : v 4 := u5x0 (d19636 v h) b41 b3 b74 b18
  have b34 : ¬ v 34 := u6x5 (d19315 v h) (neg2 b2) b153 (neg2 b70) (neg2 b4) b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b72 : ¬ v 72 := u10x0 (d19638 v h) b142 (neg2 b4) (neg2 b17) (neg2 b2) b189 b3 (neg2 b25) (neg2 b70) b74
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b76 : ¬ v 76 := u9x0 (d19639 v h) b19 b233 b197 (neg2 b73) b196 b34 (neg2 b158) b18
  have b42 : ¬ v 42 := u7x0 (d19640 v h) b41 (neg2 b2) b189 b3 b74 b18
  have b75 : v 75 := u9x0 (d18502 v h) b42 (neg2 b5) (neg2 b4) (neg2 b2) b26 b6 b74 b76
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d19642 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b157 : ¬ v 157 := u8x0 (d19438 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b80 : v 80 := u7x4 (d14934 v h) b78 b23 b47 (neg2 b41) b77 (neg2 b17)
  exact u3x3 h.g23.c3254 (neg2 b121) (neg2 b80) b26

theorem d19643 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 37 ∨ v 75 ∨ v 76 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d19644 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ ¬ v 88 ∨ v 190 ∨ v 118 ∨ v 226 ∨ v 233 ∨ v 197 ∨ ¬ v 73 ∨ v 107 ∨ v 163 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 84 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 110 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b37 : v 37 := u6x2 (d19253 v h) b75 (neg2 b84) (neg2 b34) (neg2 b2) b74
  have b42 : ¬ v 42 := u8x0 (d19643 v h) (neg2 b37) b75 b76 (neg2 b5) (neg2 b34) (neg2 b2) b74
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d19645 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 34 ∨ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b81 : ¬ v 81 := u4x2 (d17359 v h) b106 b107 b35
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b75 : v 75 := u28x0 (d19644 v h) b76 (neg2 b88) b190 b118 b226 b233 b197 (neg2 b73) b107 b163 b6 (neg2 b34) (neg2 b84) b228 b192 b120 b72 (neg2 b17) b4 (neg2 b41) (neg2 b2) b110 b26 b69 (neg2 b25) (neg2 b70) b74
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b77 : v 77 := u5x1 h.g18.c2349 b44 b46 b79 (neg2 b88)
  have b27 : v 27 := u4x3 (d17357 v h) b106 b107 (neg2 b77)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u12x12 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d19646 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  exact u4x4 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

theorem d19647 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 122 ∨ ¬ v 34 ∨ ¬ v 71 ∨ v 4 ∨ ¬ v 2 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b37 : v 37 := u6x2 (d19253 v h) b75 (neg2 b84) (neg2 b34) (neg2 b2) b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b42 : ¬ v 42 := u8x0 (d19643 v h) (neg2 b37) b75 b76 (neg2 b5) (neg2 b34) (neg2 b2) b74
  exact u3x3 h.g23.c3255 (neg2 b121) (neg2 b88) b42

theorem d19648 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b34 : v 34 := u9x0 (d19642 v h) b72 (neg2 b17) b4 (neg2 b41) b189 b3 b74 b18
  have b6 : v 6 := u10x0 (d19645 v h) (neg2 b34) b72 (neg2 b17) b4 (neg2 b41) (neg2 b2) b3 b74 b18
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b38 : v 38 := u5x1 h.g42.c5576 b12 b46 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b75 : v 75 := u9x0 (d19647 v h) (neg2 b122) (neg2 b34) (neg2 b71) b4 (neg2 b2) b3 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b80 : ¬ v 80 := u6x0 (d12537 v h) b210 b174 b246 b30 b11
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g19.c2402 b44 b45 b46 b79 b80

theorem d19649 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 5 ∨ v 234 ∨ v 198 ∨ v 196 ∨ v 6 ∨ v 122 ∨ ¬ v 75 ∨ ¬ v 85 ∨ v 34 ∨ ¬ v 17 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 158 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b27 : v 27 := u10x8 (d18653 v h) b34 b122 (neg2 b158) b26 (neg2 b2) (neg2 b5) b6 b43 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b199 : ¬ v 199 := u6x3 (d17231 v h) (neg2 b85) b43 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17277 v h) (neg2 b85) b43 b233 b234
  exact u5x5 h.g35.c4510 b18 b34 (neg2 b158) b199 b235

theorem d19650 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 6 ∨ v 81 ∨ v 77 ∨ v 73 ∨ v 124 ∨ v 71 ∨ ¬ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ v 110 ∨ v 26 ∨ v 266 ∨ ¬ v 158 ∨ v 361 ∨ v 305 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b364 : v 364 := u6x3 (d17066 v h) b4 (neg2 b158) (neg2 b72) b363 b361
  have b12 : ¬ v 12 := u4x0 h.g3.c250 (neg2 b14) (neg2 b30) (neg2 b31)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  exact u3x3 h.g54.c7288 (neg2 b364) (neg2 b248) b12

theorem d19651 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 ∨ ¬ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b156 : ¬ v 156 := u8x0 (d19444 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b43 : ¬ v 43 := u21x0 (d19650 v h) b6 b81 b77 b73 b124 b71 (neg2 b72) (neg2 b17) b4 (neg2 b41) b110 b26 b266 (neg2 b158) b361 b305 b69 (neg2 b25) (neg2 b70) b74
  have b5 : ¬ v 5 := u16x1 (d19649 v h) b43 b234 b198 b196 b6 b122 (neg2 b75) (neg2 b85) b34 (neg2 b17) (neg2 b2) b26 (neg2 b158) (neg2 b25) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u7x4 (d18854 v h) b6 (neg2 b72) (neg2 b17) (neg2 b115) b5 (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d19652 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 194 ∨ v 12 ∨ ¬ v 6 ∨ v 122 ∨ ¬ v 35 ∨ v 77 ∨ v 34 ∨ v 71 ∨ ¬ v 83 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ v 78 ∨ v 26 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b230 : v 230 := u5x4 h.g41.c5522 b12 b122 b46 b194
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  have b307 : v 307 := u5x1 (d18693 v h) b4 (neg2 b230) b3 (neg2 b70)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  exact u3x3 h.g48.c6814 (neg2 b307) (neg2 b204) b8

theorem d19653 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u8x0 (d19648 v h) (neg2 b17) b4 (neg2 b2) b189 b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b156 : ¬ v 156 := u8x0 (d19444 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b6 : v 6 := u10x0 (d19651 v h) b34 (neg2 b72) (neg2 b17) b4 (neg2 b41) (neg2 b2) b3 b74 b18
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b22 : ¬ v 22 := u18x0 (d19652 v h) b194 b12 (neg2 b6) b122 (neg2 b35) b77 b34 b71 (neg2 b83) (neg2 b17) b4 (neg2 b41) b78 b26 b3 (neg2 b25) (neg2 b70)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b76 : ¬ v 76 := u5x4 h.g12.c1377 b18 b69 b22 (neg2 b75)
  have b11 : v 11 := u6x2 (d16827 v h) b22 b18 (neg2 b75) b12 b69
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b46 : v 46 := u5x2 h.g41.c5523 b12 b122 b194 (neg2 b248)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d19654 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 72 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b81 : ¬ v 81 := u4x2 (d17359 v h) b106 b107 b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u12x12 (d18472 v h) (neg2 b87) b235 b126 b198 (neg2 b158) b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d19655 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 34 ∨ ¬ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u10x0 (d19654 v h) b6 (neg2 b34) (neg2 b72) b4 (neg2 b41) (neg2 b2) b3 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u7x4 (d18854 v h) b6 (neg2 b72) (neg2 b17) (neg2 b115) b5 (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d19656 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 194 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 83 ∨ ¬ v 72 ∨ ¬ v 17 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 26 ∨ v 261 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b81 : ¬ v 81 := u4x2 (d17359 v h) b106 b107 b35
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b230 : v 230 := u5x4 h.g39.c5007 b8 b36 b44 b194
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g35.c4529 b26 b132 b168 b204 (neg2 b230)

theorem d19657 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b72 : v 72 := u8x0 (d19648 v h) (neg2 b17) b4 (neg2 b2) b189 b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b34 : v 34 := u8x0 (d19653 v h) (neg2 b17) b4 (neg2 b2) b189 b3 b74 b18
  have b6 : v 6 := u10x0 (d19655 v h) (neg2 b34) (neg2 b72) (neg2 b17) b4 (neg2 b41) (neg2 b2) b3 b74 b18
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b107 : v 107 := u14x0 (d19656 v h) b194 (neg2 b6) (neg2 b34) (neg2 b83) (neg2 b72) (neg2 b17) b4 (neg2 b41) (neg2 b2) b26 b261 b106 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b76 : v 76 := u9x5 (d18751 v h) b73 (neg2 b34) b189 b153 b74 (neg2 b2) b18 b5
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b42 : v 42 := u8x4 (d13334 v h) b69 b26 b30 (neg2 b25) b46 (neg2 b41) b71
  have b47 : v 47 := u5x3 h.g18.c2381 b44 (neg2 b85) b46 b80
  have b13 : ¬ v 13 := u9x1 (d18750 v h) b80 b127 (neg2 b34) b78 (neg2 b2) (neg2 b158) b77 b18
  have b39 : ¬ v 39 := u4x1 h.g7.c628 (neg2 b34) (neg2 b42) (neg2 b47)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d19658 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 ∨ v 17 ∨ v 4 ∨ ¬ v 41 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b42 : v 42 := u5x0 h.g17.c2213 (neg2 b85) b46 b71 b72
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  exact u4x4 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49) (neg2 b50)

theorem d19659 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 42 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 85 ∨ v 34 ∨ ¬ v 22 ∨ v 76 ∨ ¬ v 84 ∨ ¬ v 199 ∨ v 337 ∨ v 73 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b27 : v 27 := u7x3 (d11318 v h) b74 b43 (neg2 b41) b76 b73 (neg2 b25)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b27) (neg2 b30)
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b235 : ¬ v 235 := u6x1 (d17021 v h) b19 b337 b338 b339 (neg2 b75)
  have b196 : v 196 := u6x2 (d17231 v h) (neg2 b85) b43 (neg2 b199) b198 b197
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g8.c712 (neg2 b42) (neg2 b47) (neg2 b50)
  exact u5x5 h.g19.c2589 b51 b73 (neg2 b90) b55 b76

theorem d19660 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 34 ∨ v 17 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2213 (neg2 b85) b46 b71 b72
  have b5 : ¬ v 5 := u17x0 (d19659 v h) (neg2 b42) (neg2 b30) (neg2 b38) (neg2 b85) b34 (neg2 b22) b76 (neg2 b84) (neg2 b199) b337 b73 (neg2 b41) (neg2 b2) (neg2 b158) b74 b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b27 : ¬ v 27 := u4x0 h.g6.c520 (neg2 b30) (neg2 b35) (neg2 b38)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b230 : ¬ v 230 := u6x0 (d17026 v h) b18 b337 b338 b339 (neg2 b75)
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  exact u5x5 h.g43.c5901 b14 b39 b47 b194 b230

theorem d19661 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 5 ∨ v 76 ∨ v 73 ∨ ¬ v 2 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g8.c712 (neg2 b42) (neg2 b50) (neg2 b55)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d19662 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 77 ∨ v 76 ∨ v 72 ∨ ¬ v 199 ∨ v 73 ∨ v 78 ∨ v 26 ∨ ¬ v 158 ∨ v 69 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b58 : ¬ v 58 := u4x2 h.g9.c768 (neg2 b50) (neg2 b55) (neg2 b63)
  have b57 : ¬ v 57 := u4x2 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b63)
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d19663 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 71 ∨ ¬ v 6 ∨ v 77 ∨ v 34 ∨ v 17 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b235 : ¬ v 235 := u5x1 (d17087 v h) b35 (neg2 b84) b374 b373
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b42 : ¬ v 42 := u7x0 (d19661 v h) (neg2 b50) (neg2 b5) b76 b73 (neg2 b2) b74
  have b30 : v 30 := u16x0 (d19662 v h) (neg2 b55) (neg2 b50) (neg2 b5) (neg2 b6) b77 b76 b72 (neg2 b199) b73 b78 b26 (neg2 b158) b69 (neg2 b25) b74
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b27 : v 27 := u5x0 h.g14.c1686 b73 b74 b31 b76
  have b80 : ¬ v 80 := u6x0 (d18571 v h) b250 b214 b13 b31 b178
  have b8 : v 8 := u5x0 h.g11.c1195 b77 b78 (neg2 b71) b80
  exact u9x9 (d16705 v h) b13 (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76

theorem d19664 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b17 : ¬ v 17 := u7x0 (d19657 v h) b4 (neg2 b2) b189 b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b6 : v 6 := u8x0 (d19658 v h) b34 b17 b4 (neg2 b41) b3 b74 b18
  have b71 : v 71 := u10x0 (d19660 v h) (neg2 b6) (neg2 b85) b34 b17 (neg2 b2) b189 b3 b74 b18
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b5 : ¬ v 5 := u11x0 (d19663 v h) (neg2 b71) (neg2 b6) b77 b34 b17 (neg2 b2) b189 b3 b74 b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b66 : v 66 := u7x1 (d8760 v h) b68 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b248 : v 248 := u4x0 (d16957 v h) (neg2 b66) b302 b303
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b38 : v 38 := u5x2 h.g15.c1835 b33 b37 b67 (neg2 b84)
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b335 : v 335 := u6x3 (d17016 v h) b4 (neg2 b158) (neg2 b71) b336 b333
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b307 : ¬ v 307 := u3x0 h.g48.c6816 (neg2 b216) b14
  have b308 : ¬ v 308 := u3x0 h.g49.c6824 (neg2 b252) b14
  exact u6x6 (d16969 v h) b4 (neg2 b158) b308 b305 b307 (neg2 b70)

theorem d19665 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ ¬ v 5 ∨ v 72 ∨ v 194 ∨ ¬ v 199 ∨ ¬ v 107 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 26 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : v 43 := u5x2 h.g37.c4763 b6 b35 b194 b230
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d19666 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 76 ∨ v 73 ∨ ¬ v 2 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  exact u7x7 (d18606 v h) b73 (neg2 b42) b35 (neg2 b34) b43 b74 b76

theorem d19667 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 42 ∨ v 72 ∨ ¬ v 41 ∨ v 26 ∨ v 69 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d19668 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 14 ∨ v 230 ∨ v 12 ∨ v 72 ∨ v 194 ∨ ¬ v 41 ∨ v 26 ∨ v 69 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d19669 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : ¬ v 17 := u7x0 (d19657 v h) b4 (neg2 b2) b189 b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b34 : v 34 := u7x0 (d19664 v h) b4 (neg2 b2) b189 b3 b74 b18
  have b5 : v 5 := u9x8 (d18751 v h) b73 (neg2 b34) b189 b153 b74 b76 (neg2 b2) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b6 : v 6 := u14x0 (d19665 v h) b35 (neg2 b5) b72 b194 (neg2 b199) (neg2 b107) b4 (neg2 b41) (neg2 b2) b26 b3 (neg2 b25) (neg2 b70)
  have b42 : ¬ v 42 := u7x0 (d19666 v h) (neg2 b5) (neg2 b34) b76 b73 (neg2 b2) b74
  have b71 : v 71 := u7x0 (d19667 v h) b42 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b122 : v 122 := u10x0 (d19668 v h) b14 b230 b12 b72 b194 (neg2 b41) b26 b69 (neg2 b25)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b77 : v 77 := u5x1 h.g11.c1216 b8 b12 b14 b80
  exact u3x3 h.g25.c3462 (neg2 b154) (neg2 b77) b26

theorem d19670 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d19669 v h) (neg2 b2) b189 b3 b74 b18
  have b34 : ¬ v 34 := u6x5 (d19315 v h) (neg2 b2) b153 (neg2 b70) (neg2 b4) b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b72 : ¬ v 72 := u10x0 (d19638 v h) b142 (neg2 b4) (neg2 b17) (neg2 b2) b189 b3 (neg2 b25) (neg2 b70) b74
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b76 : ¬ v 76 := u9x0 (d19639 v h) b19 b233 b197 (neg2 b73) b196 b34 (neg2 b158) b18
  have b75 : v 75 := u8x0 (d18480 v h) (neg2 b4) b43 (neg2 b2) b26 b6 b74 b76
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b31 : v 31 := u8x1 (d12305 v h) b72 b18 b26 (neg2 b77) (neg2 b75) (neg2 b73) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u5x1 h.g18.c2318 b43 (neg2 b86) b47 b76
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d19671 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 46 ∨ ¬ v 42 ∨ v 76 ∨ v 73 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d19672 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 76 ∨ v 68 ∨ v 73 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b6 : v 6 := u5x0 h.g10.c1126 b73 (neg2 b70) b14 b76
  exact u6x6 (d19450 v h) (neg2 b6) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153

theorem d19673 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : v 41 := u6x0 (d19641 v h) (neg2 b2) b189 b3 b74 b18
  have b4 : v 4 := u6x0 (d19669 v h) (neg2 b2) b189 b3 b74 b18
  have b17 : ¬ v 17 := u6x0 (d19670 v h) (neg2 b2) b189 b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b14 : v 14 := u9x0 (d19672 v h) b76 b68 b73 (neg2 b4) (neg2 b2) b189 b3 (neg2 b70)
  have b10 : ¬ v 10 := u6x4 (d19454 v h) (neg2 b14) b189 (neg2 b4) (neg2 b2) b153
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u8x8 (d19671 v h) (neg2 b14) b46 (neg2 b42) b76 b73 (neg2 b4) (neg2 b2) b74

theorem d19674 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 81 ∨ v 107 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 124 ∨ v 196 ∨ ¬ v 73 ∨ ¬ v 157 ∨ ¬ v 41 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1463 (neg2 b73) b78 b79 b80
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u12x12 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d19675 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 75 ∨ v 47 ∨ ¬ v 42 ∨ v 233 ∨ v 197 ∨ v 163 ∨ v 196 ∨ ¬ v 73 ∨ ¬ v 84 ∨ v 80 ∨ v 76 ∨ v 46 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b43 : v 43 := u5x0 h.g18.c2303 b45 b74 b75 b76
  have b44 : v 44 := u5x0 h.g19.c2408 b45 b46 b47 b80
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c625 (neg2 b34) (neg2 b42) (neg2 b44)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d19676 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 47 ∨ ¬ v 42 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 163 ∨ v 124 ∨ v 196 ∨ ¬ v 73 ∨ ¬ v 84 ∨ v 80 ∨ v 76 ∨ ¬ v 88 ∨ v 46 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b35 : v 35 := u17x0 (d19675 v h) b75 b47 (neg2 b42) b233 b197 b163 b196 (neg2 b73) (neg2 b84) b80 b76 b46 (neg2 b17) (neg2 b41) (neg2 b34) b74
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b19 : v 19 := u12x9 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b81 b18
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  exact u5x5 h.g15.c1734 b27 b29 b74 b75 b76

theorem d19677 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 6 ∨ ¬ v 73 ∨ ¬ v 157 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : v 79 := u14x0 (d19674 v h) b81 b107 b233 b125 b197 b124 b196 (neg2 b73) (neg2 b157) (neg2 b41) b3 b74 b18
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b75 : v 75 := u21x0 (d19676 v h) b47 (neg2 b42) b233 b125 b197 b163 b124 b196 (neg2 b73) (neg2 b84) b80 b76 (neg2 b88) b46 (neg2 b17) (neg2 b41) (neg2 b34) (neg2 b158) b74 b18
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d19678 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 73 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  have b22 : v 22 := u5x2 h.g12.c1406 b18 (neg2 b73) b23 b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d19679 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 46 ∨ ¬ v 71 ∨ v 4 ∨ v 122 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19680 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 17 ∨ v 4 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u5x1 (d19636 v h) b4 b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b12 : v 12 := u6x0 (d19679 v h) b46 (neg2 b71) b4 b122 b3
  have b6 : ¬ v 6 := u5x0 (d19442 v h) (neg2 b12) b189 (neg2 b10) b3
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b42 : ¬ v 42 := u11x0 (d19677 v h) b6 (neg2 b73) (neg2 b157) b72 (neg2 b17) (neg2 b41) (neg2 b34) b3 b74 b18
  have b47 : ¬ v 47 := u9x0 (d19678 v h) (neg2 b73) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d19681 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 197 ∨ v 233 ∨ v 125 ∨ v 19 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 158 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d19682 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 4 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u5x1 (d19636 v h) b4 b3 b74 b18
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b72 : v 72 := u7x0 (d19680 v h) (neg2 b17) b4 b189 b3 b74 b18
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b6 : v 6 := u10x0 (d19681 v h) b197 b233 b125 b19 (neg2 b73) (neg2 b72) (neg2 b158) (neg2 b70) b18
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  exact u5x5 h.g36.c4538 b26 b132 (neg2 b158) b204 (neg2 b230)

theorem d19683 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 76 ∨ v 72 ∨ v 194 ∨ ¬ v 199 ∨ v 73 ∨ ¬ v 41 ∨ v 4 ∨ v 122 ∨ v 26 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b31 : ¬ v 31 := u4x3 h.g3.c250 (neg2 b12) (neg2 b14) (neg2 b30)
  exact u5x5 h.g14.c1686 b27 b73 b74 b31 b76

theorem d19684 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 6 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 75 ∨ v 194 ∨ ¬ v 199 ∨ v 337 ∨ ¬ v 41 ∨ v 2 ∨ v 189 ∨ v 26 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b19 : ¬ v 19 := u6x5 (d16879 v h) (neg2 b22) (neg2 b21) (neg2 b11) b189 b153
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b230 : ¬ v 230 := u6x0 (d17026 v h) b18 b337 b338 b339 (neg2 b75)
  have b12 : v 12 := u5x0 h.g42.c5576 b38 b46 b194 b230
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  exact u5x5 (d19442 v h) (neg2 b6) (neg2 b12) b189 (neg2 b10) b3

theorem d19685 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : v 41 := u5x1 (d19636 v h) b4 b3 b74 b18
  have b17 : ¬ v 17 := u6x0 (d19682 v h) b4 b189 b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  have b6 : v 6 := u14x0 (d19683 v h) b76 b72 b194 (neg2 b199) b73 (neg2 b41) b4 b122 b26 b3 (neg2 b25) (neg2 b70) b74
  have b71 : v 71 := u15x0 (d19684 v h) (neg2 b6) (neg2 b21) b72 (neg2 b75) b194 (neg2 b199) b337 (neg2 b41) b2 b189 b26 b3 (neg2 b25) b18
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b46 : v 46 := u6x1 (d19679 v h) b12 (neg2 b71) b4 b122 b3
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b46)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b44 : v 44 := u5x0 h.g18.c2385 b45 b78 b79 (neg2 b88)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d19686 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 10 ∨ v 68 ∨ v 41 ∨ ¬ v 4 ∨ ¬ v 34 ∨ v 66 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : ¬ v 38 := u4x1 h.g7.c627 (neg2 b34) (neg2 b42) (neg2 b46)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b39 : ¬ v 39 := u4x1 h.g7.c628 (neg2 b34) (neg2 b42) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c138 (neg2 b11) (neg2 b46) (neg2 b47)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d19687 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 107 ∨ ¬ v 71 ∨ v 41 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b33 : v 33 := u8x1 (d19426 v h) (neg2 b156) (neg2 b34) (neg2 b4) b2 b41 b3 (neg2 b70)
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  exact u5x5 (d16165 v h) b107 b111 b27 b110 b106

theorem d19688 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 71 ∨ v 41 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b156 : ¬ v 156 := u8x0 (d19687 v h) b107 (neg2 b71) b41 b189 b3 b74 b18
  have b33 : v 33 := u9x3 (d19403 v h) b157 (neg2 b4) b156 (neg2 b34) b2 b41 b3 b101
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b46 : ¬ v 46 := u10x1 (d19686 v h) (neg2 b42) (neg2 b10) b68 b41 (neg2 b4) (neg2 b34) b66 b189 b153
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b47 : v 47 := u5x3 h.g17.c2165 b41 b45 b46 b68
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b39 : ¬ v 39 := u4x1 h.g7.c628 (neg2 b34) (neg2 b42) (neg2 b47)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u5x5 h.g16.c1985 b35 b37 b74 b39 (neg2 b84)

theorem d19689 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 41 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b107 : v 107 := u7x0 (d19688 v h) (neg2 b71) b41 b189 b3 b74 b18
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d19690 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b71 : ¬ v 71 := u6x0 (d19689 v h) b41 b189 b3 b74 b18
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b33 : v 33 := u5x0 h.g15.c1819 b37 b66 (neg2 b83) b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b157 : v 157 := u7x4 (d19020 v h) b41 b68 b156 b67 b3 b101
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b36 : v 36 := u5x0 h.g17.c2062 b37 b78 (neg2 b83) b80
  have b11 : ¬ v 11 := u4x1 h.g1.c135 (neg2 b9) (neg2 b45) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c303 (neg2 b10) (neg2 b45) (neg2 b46)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b79 : v 79 := u5x3 h.g13.c1463 b20 (neg2 b73) b78 b80
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d19691 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 72 ∨ ¬ v 17 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u6x0 (d19690 v h) (neg2 b17) b189 b3 b74 b18
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b47 : ¬ v 47 := u9x0 (d19678 v h) (neg2 b73) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b157 : ¬ v 157 := u11x3 (d19677 v h) (neg2 b42) b6 (neg2 b73) b72 (neg2 b17) (neg2 b41) (neg2 b34) b3 b74 b18
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b83 : ¬ v 83 := u5x3 h.g15.c1820 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b80 : ¬ v 80 := u7x0 (d15252 v h) b174 b246 b210 b138 b30 (neg2 b77)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  exact u9x9 (d19372 v h) b157 b156 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101

theorem d19692 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 4 ∨ ¬ v 34 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d19693 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 71 ∨ ¬ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  exact u4x4 (d14442 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)

theorem d19694 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 71 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  exact u4x4 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d19695 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u6x0 (d19690 v h) (neg2 b17) b189 b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b6 : ¬ v 6 := u6x0 (d19692 v h) (neg2 b10) (neg2 b4) (neg2 b34) b189 b153
  have b72 : v 72 := u7x1 (d19691 v h) b6 (neg2 b17) b189 b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b33 : v 33 := u5x0 h.g15.c1819 b37 b66 (neg2 b83) b68
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u8x0 (d19694 v h) b71 (neg2 b41) (neg2 b17) b26 b69 (neg2 b25) b18
  have b30 : v 30 := u8x2 (d13334 v h) b69 b26 (neg2 b25) b42 b46 (neg2 b41) b71
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  exact u5x5 h.g12.c1375 b18 b69 b22 b71 b24

theorem d19696 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 75 ∨ v 194 ∨ ¬ v 199 ∨ ¬ v 41 ∨ v 337 ∨ ¬ v 4 ∨ v 2 ∨ v 189 ∨ v 26 ∨ v 338 ∨ v 153 ∨ v 69 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b19 : ¬ v 19 := u6x5 (d16879 v h) (neg2 b22) (neg2 b21) (neg2 b11) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b230 : ¬ v 230 := u6x0 (d17026 v h) b18 b337 b338 b339 (neg2 b75)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d19697 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : ¬ v 2 := u5x0 (d19673 v h) b189 b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u4x0 (d19496 v h) b2 b153 b189
  have b4 : v 4 := u5x0 (d19685 v h) b189 b3 b74 b18
  have b17 : ¬ v 17 := u5x0 (d19695 v h) b189 b3 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b41 : v 41 := u5x0 (d19469 v h) b17 b3 b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  have b71 : v 71 := u17x0 (d19696 v h) (neg2 b21) b72 (neg2 b75) b194 (neg2 b199) (neg2 b41) b337 (neg2 b4) b2 b189 b26 b338 b153 b69 (neg2 b25) b18
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  exact u6x6 (d19692 v h) (neg2 b6) (neg2 b10) (neg2 b4) (neg2 b34) b189 b153

theorem d19698 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 41 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b2 : v 2 := u3x1 (d17385 v h) b275 (neg2 b230)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b4 : v 4 := u5x0 (d19636 v h) b41 b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b283 : v 283 := u6x3 (d13258 v h) b18 b281 (neg2 b230) (neg2 b73) (neg2 b158)
  have b208 : v 208 := u2x1 h.g46.c6611 (neg2 b283)
  have b37 : v 37 := u4x1 (d19543 v h) (neg2 b208) b9 b153
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57)
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  have b199 : v 199 := u5x3 h.g35.c4511 b18 b34 (neg2 b158) (neg2 b230)
  have b127 : v 127 := u5x1 h.g40.c5283 b21 b45 (neg2 b208) b61
  have b132 : v 132 := u5x1 h.g41.c5364 b29 b45 (neg2 b208) b61
  have b20 : v 20 := u3x2 h.g47.c6615 (neg2 b283) (neg2 b204)
  have b19 : v 19 := u3x2 h.g47.c6614 (neg2 b283) (neg2 b199)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d19699 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b4 : v 4 := u5x0 (d19636 v h) b41 b3 b74 b18
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b2 : v 2 := u3x1 (d17385 v h) b275 (neg2 b230)
  have b71 : ¬ v 71 := u5x0 (d19698 v h) b41 b3 b74 b18
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b283 : v 283 := u6x3 (d13258 v h) b18 b281 (neg2 b230) (neg2 b73) (neg2 b158)
  have b208 : v 208 := u2x1 h.g46.c6611 (neg2 b283)
  have b37 : v 37 := u4x1 (d19543 v h) (neg2 b208) b9 b153
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57)
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  have b199 : v 199 := u5x3 h.g35.c4511 b18 b34 (neg2 b158) (neg2 b230)
  have b127 : v 127 := u5x1 h.g40.c5283 b21 b45 (neg2 b208) b61
  have b132 : v 132 := u5x1 h.g41.c5364 b29 b45 (neg2 b208) b61
  have b20 : v 20 := u3x2 h.g47.c6615 (neg2 b283) (neg2 b204)
  have b19 : v 19 := u3x2 h.g47.c6614 (neg2 b283) (neg2 b199)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d19700 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 71 ∨ v 4 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b336 : v 336 := u6x4 (d17016 v h) b4 (neg2 b158) (neg2 b71) b335 b333
  have b12 : v 12 := u3x2 h.g51.c7056 (neg2 b336) (neg2 b248)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b41 : v 41 := u4x0 (d19699 v h) b3 b74 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : v 42 := u9x3 (d19446 v h) b34 (neg2 b189) b4 (neg2 b41) (neg2 b17) b3 b74 b18
  have b157 : ¬ v 157 := u8x0 (d19438 v h) b34 b4 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b240 : v 240 := u5x4 h.g36.c4597 b26 b34 (neg2 b158) b50
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b8 : v 8 := u3x2 h.g48.c6822 (neg2 b308) (neg2 b240)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d19701 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 4 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u4x0 (d19699 v h) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : v 34 := u6x0 (d19700 v h) (neg2 b71) b4 b3 b74 b18
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b73 : ¬ v 73 := u9x1 (d19678 v h) (neg2 b47) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b39 : ¬ v 39 := u4x1 h.g7.c622 (neg2 b33) (neg2 b41) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  exact u8x8 (d11437 v h) b77 (neg2 b84) b23 (neg2 b17) b78 b39 (neg2 b76) (neg2 b33)

theorem d19702 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : v 72 := u5x0 (d19701 v h) b4 b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b156 : ¬ v 156 := u5x0 (d18978 v h) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b83)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d19703 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 49 ∨ ¬ v 116 ∨ ¬ v 71 ∨ ¬ v 4 ∨ ¬ v 41 ∨ v 26 ∨ ¬ v 158 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b58 : v 58 := u5x4 h.g36.c4599 b26 b34 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4516 b18 b34 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b233 : v 233 := u4x2 (d17273 v h) b93 (neg2 b235) b234
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b6 : v 6 := u3x2 h.g31.c3973 (neg2 b233) (neg2 b71)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  exact u3x3 h.g22.c3150 (neg2 b107) (neg2 b95) b59

theorem d19704 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 34 ∨ v 72 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b41 : v 41 := u4x0 (d19699 v h) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b75 : ¬ v 75 := u10x1 (d19445 v h) b72 b34 (neg2 b189) b42 (neg2 b41) (neg2 b17) b3 (neg2 b25) b18
  have b73 : ¬ v 73 := u9x1 (d19678 v h) (neg2 b47) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d19705 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 72 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b4 : v 4 := u4x0 (d19702 v h) b3 b74 b18
  have b41 : v 41 := u4x0 (d19699 v h) b3 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b42 : v 42 := u6x0 (d19704 v h) b34 b72 b3 b74 b18
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b2 : ¬ v 2 := u12x1 (d19703 v h) (neg2 b42) b34 (neg2 b49) (neg2 b116) (neg2 b71) (neg2 b4) (neg2 b41) b26 (neg2 b158) b106 b18
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d19706 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u4x0 (d19699 v h) b3 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : v 34 := u5x0 (d19705 v h) b72 b3 b74 b18
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b73 : ¬ v 73 := u9x1 (d19678 v h) (neg2 b47) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b39 : ¬ v 39 := u4x1 h.g7.c622 (neg2 b33) (neg2 b41) (neg2 b47)
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b77 : v 77 := u8x0 (d11437 v h) (neg2 b84) b23 (neg2 b17) b78 b39 (neg2 b76) (neg2 b33)
  exact u3x3 h.g25.c3462 (neg2 b154) (neg2 b77) b26

theorem d19707 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 49 ∨ ¬ v 115 ∨ ¬ v 72 ∨ ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 41 ∨ v 303 ∨ v 26 ∨ v 261 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b58 : v 58 := u5x4 h.g36.c4599 b26 b34 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4516 b18 b34 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b234 : v 234 := u4x3 (d17273 v h) b93 (neg2 b235) b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b6 : v 6 := u3x2 h.g31.c3981 (neg2 b234) (neg2 b72)
  have b66 : v 66 := u5x2 h.g20.c2792 b57 b61 b67 (neg2 b96)
  have b62 : v 62 := u5x2 h.g20.c2810 b57 b61 b67 (neg2 b96)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b302 : v 302 := u5x3 (d16961 v h) b5 (neg2 b235) (neg2 b66) b303
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b176 : v 176 := u2x1 h.g48.c6769 (neg2 b302)
  exact u3x3 (d12730 v h) (neg2 b176) b12 b261

theorem d19708 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 71 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u8x0 (d19694 v h) b71 (neg2 b41) (neg2 b17) b26 b69 (neg2 b25) b18
  have b30 : v 30 := u8x2 (d13334 v h) b69 b26 (neg2 b25) b42 b46 (neg2 b41) b71
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  exact u5x5 h.g12.c1375 b18 b69 b22 b71 b24

theorem d19709 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 115 ∨ ¬ v 72 ∨ ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 41 ∨ v 303 ∨ v 26 ∨ v 261 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b2 : ¬ v 2 := u13x1 (d19707 v h) (neg2 b42) b34 (neg2 b49) (neg2 b115) (neg2 b72) (neg2 b4) (neg2 b10) (neg2 b41) b303 b26 b261 b18
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d19710 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u4x0 (d19634 v h) b3 b74 b18
  have b189 : v 189 := u4x0 (d19697 v h) b3 b74 b18
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b41 : v 41 := u4x0 (d19699 v h) b3 b74 b18
  have b10 : v 10 := u6x0 (d19439 v h) (neg2 b41) (neg2 b17) b3 b74 b18
  have b4 : v 4 := u4x0 (d19702 v h) b3 b74 b18
  have b72 : v 72 := u4x0 (d19706 v h) b3 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b42 : v 42 := u8x0 (d19708 v h) b71 (neg2 b41) (neg2 b17) b26 b69 (neg2 b25) b18
  have b34 : v 34 := u12x0 (d19709 v h) (neg2 b42) (neg2 b49) (neg2 b115) (neg2 b72) (neg2 b4) (neg2 b10) (neg2 b41) b303 b26 b261 b18
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d19711 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 261 ∨ v 148 ∨ ¬ v 73 ∨ ¬ v 87 ∨ ¬ v 42 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b256 : ¬ v 256 := u5x2 (d17315 v h) b24 (neg2 b73) b254 b255
  have b220 : ¬ v 220 := u5x2 (d17267 v h) b24 (neg2 b73) b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d19712 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 42 ∨ v 30 ∨ v 81 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b32 : ¬ v 32 := u11x0 (d19711 v h) b261 b148 (neg2 b73) (neg2 b87) (neg2 b42) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70)
  have b29 : v 29 := u5x1 h.g15.c1754 b27 b30 b75 b32
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b67 : v 67 := u10x6 (d18987 v h) b45 b243 b207 b41 (neg2 b87) (neg2 b73) b68 b9 b282
  have b170 : v 170 := u8x3 (d12992 v h) b10 (neg2 b76) b206 b242 b134 b21 (neg2 b70)
  exact u3x3 h.g26.c3566 (neg2 b170) (neg2 b67) b9

theorem d19713 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 42 ∨ v 30 ∨ v 33 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b116 : ¬ v 116 := u12x0 (d19712 v h) (neg2 b158) (neg2 b2) (neg2 b42) b30 b81 b34 (neg2 b26) b4 b41 b74 b18
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : v 261 := u13x1 (d18669 v h) b5 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d19714 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 9 ∨ v 67 ∨ v 151 ∨ ¬ v 84 ∨ v 33 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b66 : v 66 := u5x2 h.g15.c1817 b33 b37 b67 (neg2 b84)
  exact u4x4 (d17162 v h) (neg2 b66) (neg2 b153) b152 b151

theorem d19715 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 46 ∨ ¬ v 45 ∨ v 80 ∨ v 77 ∨ ¬ v 10 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  exact u4x4 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b44) (neg2 b45)

theorem d19716 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 10 ∨ v 162 ∨ ¬ v 84 ∨ ¬ v 163 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 42 ∨ v 30 ∨ ¬ v 38 ∨ v 33 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b76 : v 76 := u7x3 (d18662 v h) b43 (neg2 b25) b33 b189 (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g15.c1753 b27 b29 b30 b75
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b45 : v 45 := u5x1 h.g18.c2305 b43 b74 b75 b48
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b37 : v 37 := u7x0 (d19714 v h) b9 b67 b151 (neg2 b84) b33 b189
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b79 : v 79 := u7x0 (d19715 v h) b46 (neg2 b45) b80 b77 (neg2 b10) (neg2 b70)
  have b160 : v 160 := u7x3 (d18632 v h) (neg2 b79) b162 (neg2 b163) b43 b27 b106
  have b6 : v 6 := u3x2 h.g26.c3501 (neg2 b160) (neg2 b70)
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  exact u8x8 (d18718 v h) b80 b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106

theorem d19717 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 162 ∨ ¬ v 84 ∨ ¬ v 163 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 42 ∨ v 30 ∨ ¬ v 38 ∨ v 33 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b107 : v 107 := u16x0 (d19716 v h) (neg2 b10) b162 (neg2 b84) (neg2 b163) (neg2 b122) (neg2 b2) (neg2 b42) b30 (neg2 b38) b33 (neg2 b26) b189 b4 b74 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d19718 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 21 ∨ ¬ v 37 ∨ v 151 ∨ ¬ v 76 ∨ v 75 ∨ v 10 ∨ v 152 ∨ v 68 ∨ ¬ v 2 ∨ ¬ v 42 ∨ v 30 ∨ ¬ v 38 ∨ ¬ v 26 ∨ v 189 ∨ v 41 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 h.g1.c125 (neg2 b2) (neg2 b42) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c643 (neg2 b38) (neg2 b46) (neg2 b48)
  have b29 : v 29 := u5x1 h.g15.c1754 b27 b30 b75 b32
  have b153 : v 153 := u4x3 (d19517 v h) b15 b40 b189
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b67 : v 67 := u5x3 h.g17.c2150 b41 b45 (neg2 b86) b68
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19719 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 46 ∨ v 27 ∨ v 75 ∨ v 10 ∨ v 162 ∨ v 68 ∨ ¬ v 163 ∨ ¬ v 42 ∨ v 12 ∨ v 30 ∨ ¬ v 26 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b16 : v 16 := u5x4 h.g11.c1185 b6 b10 b12 b75
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b29 : v 29 := u5x1 h.g15.c1754 b27 b30 b75 b32
  have b45 : v 45 := u5x1 h.g17.c2162 b41 b46 (neg2 b87) b68
  exact u4x4 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42) (neg2 b45)

theorem d19720 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 46 ∨ v 21 ∨ ¬ v 76 ∨ v 75 ∨ v 10 ∨ v 68 ∨ ¬ v 2 ∨ ¬ v 42 ∨ v 30 ∨ ¬ v 26 ∨ v 41 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b87 : ¬ v 87 := u5x3 h.g17.c2162 b41 b45 b46 b68
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b67 : v 67 := u5x3 h.g17.c2159 b41 b45 b46 b68
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b29 : v 29 := u5x1 h.g15.c1754 b27 b30 b75 b32
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19721 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 73 ∨ ¬ v 116 ∨ v 158 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 33 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b10 : ¬ v 10 := u15x0 (d19717 v h) b162 (neg2 b84) (neg2 b163) (neg2 b122) (neg2 b2) (neg2 b42) b30 (neg2 b38) b33 (neg2 b26) b189 b4 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b46 : ¬ v 46 := u18x0 (d19718 v h) b21 (neg2 b37) b151 (neg2 b76) b75 b10 b152 b68 (neg2 b2) (neg2 b42) b30 (neg2 b38) (neg2 b26) b189 b41 (neg2 b70) b74
  have b6 : v 6 := u16x0 (d19719 v h) b46 b27 b75 b10 b162 b68 (neg2 b163) (neg2 b42) b12 b30 (neg2 b26) b41 (neg2 b3) (neg2 b25) (neg2 b70)
  have b45 : v 45 := u14x0 (d19720 v h) b46 b21 (neg2 b76) b75 b10 b68 (neg2 b2) (neg2 b42) b30 (neg2 b26) b41 (neg2 b70) b74
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b80 : ¬ v 80 := u5x4 h.g15.c1753 b27 b29 b30 b75
  have b78 : v 78 := u8x1 (d18718 v h) b80 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b79 : v 79 := u7x0 (d18720 v h) b80 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  exact u7x7 (d18632 v h) (neg2 b79) b162 (neg2 b163) b160 b43 b27 b106

theorem d19722 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 116 ∨ v 158 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 33 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b10 : ¬ v 10 := u15x0 (d19717 v h) b162 (neg2 b84) (neg2 b163) (neg2 b122) (neg2 b2) (neg2 b42) b30 (neg2 b38) b33 (neg2 b26) b189 b4 b74 b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b75 : v 75 := u16x0 (d19721 v h) (neg2 b73) (neg2 b116) b158 (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) b33 b34 (neg2 b26) b189 b4 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b35 : v 35 := u5x1 h.g37.c4754 b6 (neg2 b163) b194 b230
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  exact u5x5 h.g17.c2159 b41 b45 b46 b67 b68

theorem d19723 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 158 ∨ ¬ v 2 ∨ v 33 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  exact u7x7 (d18630 v h) b73 b6 b27 (neg2 b25) b74 b76 (neg2 b3)

theorem d19724 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 194 ∨ v 230 ∨ ¬ v 76 ∨ v 161 ∨ ¬ v 163 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 85 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b35 : v 35 := u5x1 h.g37.c4754 b6 (neg2 b163) b194 b230
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  exact u3x3 h.g26.c3518 (neg2 b162) (neg2 b76) b19

theorem d19725 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 29 ∨ v 161 ∨ v 228 ∨ v 192 ∨ ¬ v 73 ∨ ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ ¬ v 26 ∨ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b80 : ¬ v 80 := u5x4 h.g15.c1735 b27 b29 b74 b75
  have b6 : v 6 := u10x0 (d19724 v h) b194 b230 (neg2 b76) b161 (neg2 b163) (neg2 b38) (neg2 b22) b85 (neg2 b70)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b78 : v 78 := u8x1 (d18718 v h) b80 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : v 160 := u6x5 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b162
  exact u3x3 h.g26.c3503 (neg2 b160) (neg2 b78) b27

theorem d19726 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 161 ∨ v 228 ∨ v 192 ∨ ¬ v 73 ∨ ¬ v 163 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 33 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u16x0 (d19725 v h) b29 b161 b228 b192 (neg2 b73) (neg2 b163) (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) (neg2 b26) b4 b85 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d19727 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 45 ∨ v 27 ∨ v 21 ∨ v 228 ∨ v 192 ∨ v 87 ∨ ¬ v 83 ∨ ¬ v 73 ∨ v 158 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 124 ∨ ¬ v 26 ∨ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b6 : v 6 := u10x0 (d19724 v h) b194 b230 (neg2 b76) b161 (neg2 b163) (neg2 b38) (neg2 b22) b85 (neg2 b70)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : v 160 := u5x4 (d17169 v h) b85 (neg2 b163) b161 b162
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b35 : ¬ v 35 := u11x0 (d18556 v h) b77 (neg2 b38) b78 b30 b194 b230 b158 (neg2 b5) (neg2 b6) (neg2 b70)
  have b111 : v 111 := u6x1 (d19449 v h) b107 b110 (neg2 b2) (neg2 b26) b106
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b127 : v 127 := u5x1 h.g40.c5278 b21 b45 b199 b235
  exact u6x6 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125 b126

theorem d19728 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 33 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u13x0 (d19713 v h) (neg2 b2) (neg2 b42) b30 b33 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : v 73 := u9x0 (d19723 v h) b158 (neg2 b2) b33 (neg2 b26) b189 b4 b74 b18
  have b116 : ¬ v 116 := u15x1 (d19722 v h) (neg2 b73) b158 (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) b33 b34 (neg2 b26) b189 b4 b41 b74 b18
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b29 : v 29 := u18x0 (d19726 v h) b161 b228 b192 (neg2 b73) (neg2 b163) (neg2 b122) (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) b33 (neg2 b26) b189 b4 b85 b74 b18
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b27 : ¬ v 27 := u6x0 (d19106 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b75 : v 75 := u20x0 (d19727 v h) b45 b27 b21 b228 b192 b87 (neg2 b83) (neg2 b73) b158 (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) b124 (neg2 b26) b4 b85 b74 b18
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u4x1 (d19527 v h) b5 b189 (neg2 b163)
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  exact u5x5 h.g17.c2165 b41 b45 b46 b47 b68

theorem d19729 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 34 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b158 : ¬ v 158 := u4x2 (d19495 v h) b34 b2 b189
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d19730 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 274 ∨ v 21 ∨ v 176 ∨ v 122 ∨ v 230 ∨ v 125 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 158 ∨ ¬ v 46 ∨ v 42 ∨ ¬ v 22 ∨ v 124 ∨ v 34 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b43 : v 43 := u8x6 (d18650 v h) b230 b42 b34 b122 (neg2 b158) b6 b18
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b267 : ¬ v 267 := u7x0 (d18429 v h) b11 b176 b274 b21 b6 (neg2 b70)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  exact u6x6 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125 b126

theorem d19731 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 144 ∨ v 180 ∨ v 122 ∨ v 194 ∨ v 230 ∨ v 134 ∨ v 125 ∨ v 75 ∨ ¬ v 158 ∨ ¬ v 46 ∨ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b23 : ¬ v 23 := u7x0 (d18448 v h) b230 b194 b122 (neg2 b22) (neg2 b17) (neg2 b3)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b40 : ¬ v 40 := u4x1 h.g7.c643 (neg2 b38) (neg2 b46) (neg2 b48)
  have b153 : v 153 := u4x3 (d19517 v h) b15 b40 b189
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b6 : v 6 := u18x0 (d19730 v h) b274 b21 b176 b122 b230 b125 (neg2 b5) (neg2 b73) (neg2 b76) (neg2 b158) (neg2 b46) b42 (neg2 b22) b124 b34 (neg2 b70) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b267 : ¬ v 267 := u8x0 (d18674 v h) b144 b180 b281 b23 (neg2 b73) b282 b19
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d19732 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 158 ∨ ¬ v 46 ∨ v 42 ∨ v 81 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b23 : ¬ v 23 := u7x0 (d18448 v h) b230 b194 b122 (neg2 b22) (neg2 b17) (neg2 b3)
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b10 : ¬ v 10 := u19x0 (d19731 v h) b144 b180 b122 b194 b230 b134 b125 b75 (neg2 b158) (neg2 b46) b42 (neg2 b38) (neg2 b22) b34 (neg2 b26) b189 b74 b18
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b21 : ¬ v 21 := u4x0 h.g5.c443 (neg2 b22) (neg2 b45) (neg2 b46)
  have b6 : v 6 := u18x0 (d19730 v h) b274 b21 b176 b122 b230 b125 (neg2 b5) (neg2 b73) (neg2 b76) (neg2 b158) (neg2 b46) b42 (neg2 b22) b124 b34 (neg2 b70) b18
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b267 : ¬ v 267 := u8x0 (d18674 v h) b144 b180 b281 b23 (neg2 b73) b282 b19
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d19733 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 46 ∨ v 42 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 33 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b75 : v 75 := u14x0 (d19732 v h) (neg2 b158) (neg2 b46) b42 b81 (neg2 b38) (neg2 b22) b34 (neg2 b26) b189 b4 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b281 : v 281 := u12x1 (d18673 v h) b34 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b19 b101 b81
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  exact u2x2 h.g46.c6595 (neg2 b281) b136

theorem d19734 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 163 ∨ v 190 ∨ v 226 ∨ ¬ v 122 ∨ v 42 ∨ v 118 ∨ ¬ v 38 ∨ ¬ v 22 ∨ v 34 ∨ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b6 : v 6 := u10x0 (d19724 v h) b194 b230 (neg2 b76) b161 (neg2 b163) (neg2 b38) (neg2 b22) b85 (neg2 b70)
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d19735 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u7x0 (d15246 v h) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b42 : ¬ v 42 := u13x1 (d19728 v h) (neg2 b2) (neg2 b38) (neg2 b22) b33 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b158 : ¬ v 158 := u13x0 (d19733 v h) (neg2 b46) b42 (neg2 b38) (neg2 b22) b33 b34 (neg2 b26) b189 b4 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b73 : v 73 := u9x0 (d19723 v h) b158 (neg2 b2) b33 (neg2 b26) b189 b4 b74 b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b76 : ¬ v 76 := u14x0 (d19734 v h) (neg2 b163) b190 b226 (neg2 b122) b42 b118 (neg2 b38) (neg2 b22) b34 b4 b85 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b161 : v 161 := u10x3 (d18441 v h) (neg2 b261) b85 b42 b120 b4 b160 (neg2 b70) b118 b18
  exact u3x3 h.g26.c3510 (neg2 b161) (neg2 b75) b19

theorem d19736 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 158 ∨ ¬ v 42 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b30 : v 30 := u13x3 (d19713 v h) (neg2 b158) (neg2 b2) (neg2 b42) b33 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b21 : v 21 := u5x1 h.g12.c1427 b18 b22 b71 b72
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b76 : ¬ v 76 := u5x4 (d18011 v h) b22 b11 b174 (neg2 b75)
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d19737 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 122 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 81 ∨ ¬ v 158 ∨ ¬ v 42 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b6 : ¬ v 6 := u13x4 (d18557 v h) b34 (neg2 b5) (neg2 b2) (neg2 b26) b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  exact u17x17 (d18641 v h) b122 (neg2 b158) b156 b228 b192 b120 b4 (neg2 b2) b154 b190 b226 (neg2 b5) b6 b43 (neg2 b70) b118 b18

theorem d19738 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 158 ∨ ¬ v 42 ∨ ¬ v 69 ∨ v 71 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b81 : ¬ v 81 := u5x1 h.g15.c1888 b34 b38 b71 b72
  have b116 : ¬ v 116 := u12x0 (d19712 v h) (neg2 b158) (neg2 b2) (neg2 b42) b30 b81 b34 (neg2 b26) b4 b41 b74 b18
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : ¬ v 122 := u7x1 (d19113 v h) b118 (neg2 b33) b120 b121 (neg2 b3) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b5 : ¬ v 5 := u16x0 (d19737 v h) b122 b228 b192 b156 b81 (neg2 b158) (neg2 b42) (neg2 b69) (neg2 b2) b34 (neg2 b26) b4 b154 b74 b18
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b27 : v 27 := u13x7 (d18669 v h) b5 b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) (neg2 b25) b74 b76 (neg2 b3) b18
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  exact u4x4 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d19739 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 42 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u12x0 (d19736 v h) (neg2 b158) (neg2 b42) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b22 : ¬ v 22 := u14x0 (d19738 v h) (neg2 b33) (neg2 b158) (neg2 b42) (neg2 b69) b71 (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d19740 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 38 ∨ v 12 ∨ v 158 ∨ ¬ v 69 ∨ v 34 ∨ v 4 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d19741 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 42 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b158 : ¬ v 158 := u11x0 (d19739 v h) (neg2 b42) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u9x0 (d19723 v h) b158 (neg2 b2) b33 (neg2 b26) b189 b4 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u13x2 (d19728 v h) (neg2 b2) (neg2 b42) (neg2 b22) b33 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u9x0 (d19740 v h) b38 b12 b158 (neg2 b69) b34 b4 (neg2 b70) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d19742 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 33 ∨ v 158 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b76 : ¬ v 76 := u9x0 (d19740 v h) b38 b12 b158 (neg2 b69) b34 b4 (neg2 b70) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d19743 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b158 : ¬ v 158 := u11x0 (d19739 v h) (neg2 b42) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b33 : v 33 := u11x0 (d19741 v h) (neg2 b42) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b22 : ¬ v 22 := u10x0 (d19742 v h) (neg2 b33) b158 (neg2 b69) (neg2 b2) b34 (neg2 b26) b4 b74 b18
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  exact u7x7 (d19113 v h) b118 (neg2 b122) (neg2 b33) b120 b121 (neg2 b3) b101

theorem d19744 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 22 ∨ v 81 ∨ ¬ v 158 ∨ v 42 ∨ ¬ v 69 ∨ v 34 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b6 : v 6 := u4x2 (d17356 v h) b106 b107 (neg2 b69)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b23 : ¬ v 23 := u7x0 (d18448 v h) b230 b194 b122 (neg2 b22) (neg2 b17) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  exact u6x6 (d17070 v h) (neg2 b252) b23 b367 b365 (neg2 b76) b366

theorem d19745 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 33 ∨ ¬ v 158 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u10x0 (d19743 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b76 : ¬ v 76 := u11x0 (d19744 v h) (neg2 b22) b81 (neg2 b158) b42 (neg2 b69) b34 b4 b41 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b38 : ¬ v 38 := u13x3 (d19733 v h) (neg2 b158) (neg2 b46) b42 (neg2 b22) b33 b34 (neg2 b26) b189 b4 b41 b74 b18
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b153 : v 153 := u4x3 (d19538 v h) b11 b38 b189
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b235 : ¬ v 235 := u6x1 (d17021 v h) b19 b337 b338 b339 (neg2 b75)
  have b248 : ¬ v 248 := u5x1 (d17040 v h) b38 (neg2 b83) b346 b345
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b211 : v 211 := u4x2 (d17249 v h) b11 (neg2 b212) b210
  have b92 : ¬ v 92 := u3x1 h.g25.c3455 (neg2 b152) b49
  exact u2x2 h.g30.c3830 (neg2 b211) b92

theorem d19746 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 158 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u10x0 (d19743 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b22 : ¬ v 22 := u12x0 (d19745 v h) b33 (neg2 b158) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b21 : v 21 := u5x1 h.g12.c1427 b18 b22 b71 b72
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b6 : v 6 := u8x1 (d18661 v h) (neg2 b21) b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  exact u17x17 (d18670 v h) b73 b178 b193 b122 (neg2 b157) b192 (neg2 b158) (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b43) b27 (neg2 b25) b101 b74 b76 (neg2 b3)

theorem d19747 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 158 ∨ v 42 ∨ ¬ v 69 ∨ v 71 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b37 : v 37 := u5x1 h.g16.c1915 b34 b38 b71 b72
  have b81 : ¬ v 81 := u5x1 h.g15.c1888 b34 b38 b71 b72
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b76 : ¬ v 76 := u11x0 (d19744 v h) (neg2 b22) b81 (neg2 b158) b42 (neg2 b69) b34 b4 b41 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b122 : ¬ v 122 := u7x1 (d19113 v h) b118 (neg2 b33) b120 b121 (neg2 b3) b101
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b19 : v 19 := u12x9 (d18673 v h) b34 b281 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b101 b81
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : ¬ v 43 := u4x2 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b46)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d19748 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u10x0 (d19743 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u11x0 (d19746 v h) (neg2 b158) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b22 : ¬ v 22 := u14x0 (d19747 v h) (neg2 b33) (neg2 b158) b42 (neg2 b69) b71 (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d19749 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 22 ∨ v 158 ∨ v 42 ∨ ¬ v 69 ∨ v 34 ∨ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b38 : v 38 := u9x1 (d19740 v h) (neg2 b76) b12 b158 (neg2 b69) b34 b4 (neg2 b70) b18
  exact u14x14 (d19734 v h) (neg2 b76) (neg2 b163) b190 b226 (neg2 b122) b42 b118 (neg2 b38) (neg2 b22) b34 b4 b85 b74 b18

theorem d19750 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 158 ∨ v 42 ∨ ¬ v 69 ∨ v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u9x0 (d19723 v h) b158 (neg2 b2) b33 (neg2 b26) b189 b4 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b76 : ¬ v 76 := u10x0 (d19749 v h) (neg2 b22) b158 b42 (neg2 b69) b34 b4 b85 b74 b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b199 : v 199 := u12x0 (d15901 v h) b74 (neg2 b70) b42 b127 b27 b4 b18 (neg2 b69) (neg2 b25) b118 b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b308 : v 308 := u6x2 (d16965 v h) b6 (neg2 b163) b305 b307 (neg2 b70)
  have b280 : v 280 := u6x5 (d16916 v h) b6 (neg2 b163) b279 (neg2 b69) b277
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  exact u3x3 h.g46.c6591 (neg2 b280) (neg2 b248) b12

theorem d19751 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b69 : v 69 := u10x0 (d19735 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b42 : ¬ v 42 := u10x0 (d19743 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u10x0 (d19748 v h) b71 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b33 : v 33 := u13x0 (d19750 v h) b158 b42 (neg2 b69) b71 b34 (neg2 b26) b189 b4 b72 b85 b74 b18
  have b22 : ¬ v 22 := u10x0 (d19742 v h) (neg2 b33) b158 (neg2 b69) (neg2 b2) b34 (neg2 b26) b4 b74 b18
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  exact u7x7 (d19113 v h) b118 (neg2 b122) (neg2 b33) b120 b121 (neg2 b3) b101

theorem d19752 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 75 ∨ ¬ v 88 ∨ ¬ v 42 ∨ ¬ v 71 ∨ ¬ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  have b69 : v 69 := u5x1 h.g12.c1376 b18 b22 (neg2 b75) b72
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  exact u6x6 (d14517 v h) (neg2 b88) (neg2 b69) b176 (neg2 b71) b46 b12

theorem d19753 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 42 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : v 71 := u9x0 (d19751 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b30 : ¬ v 30 := u9x0 (d19752 v h) (neg2 b75) (neg2 b88) (neg2 b42) (neg2 b71) (neg2 b26) b72 b74 b18
  have b33 : v 33 := u13x4 (d19713 v h) (neg2 b158) (neg2 b2) (neg2 b42) b30 b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b69 : v 69 := u8x6 (d18923 v h) b72 (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b6 : v 6 := u5x0 h.g11.c1141 (neg2 b69) b74 (neg2 b71) b76
  have b122 : ¬ v 122 := u7x1 (d19113 v h) b118 (neg2 b33) b120 b121 (neg2 b3) b101
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b81 : ¬ v 81 := u5x1 h.g16.c1891 b34 b38 (neg2 b83) b72
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  exact u16x16 (d19737 v h) (neg2 b5) b122 b228 b192 b156 b81 (neg2 b158) (neg2 b42) (neg2 b69) (neg2 b2) b34 (neg2 b26) b4 b154 b74 b18

theorem d19754 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 158 ∨ ¬ v 42 ∨ ¬ v 71 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  exact u3x3 (d17352 v h) b5 b106 b107

theorem d19755 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 33 ∨ v 158 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 34 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3927 (neg2 b81) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3695 (neg2 b81) b34
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d19756 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : v 71 := u9x0 (d19751 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u10x0 (d19753 v h) (neg2 b42) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b33 : v 33 := u10x0 (d19754 v h) b158 (neg2 b42) (neg2 b71) (neg2 b2) (neg2 b26) b189 b4 b74 b18
  have b76 : ¬ v 76 := u10x0 (d19755 v h) (neg2 b33) b158 b228 b192 b120 b34 b4 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b121 : v 121 := u7x4 (d19113 v h) b118 (neg2 b122) (neg2 b33) b120 (neg2 b3) b101
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g42.c5576 b12 b38 b46 b194 b230

theorem d19757 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 46 ∨ v 12 ∨ v 122 ∨ v 193 ∨ v 229 ∨ ¬ v 71 ∨ v 4 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19758 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 122 ∨ ¬ v 43 ∨ v 27 ∨ v 193 ∨ v 76 ∨ ¬ v 157 ∨ ¬ v 158 ∨ v 178 ∨ v 192 ∨ ¬ v 71 ∨ ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  exact u17x17 (d18670 v h) b73 b178 b193 b122 (neg2 b157) b192 (neg2 b158) (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b43) b27 (neg2 b25) b101 b74 b76 (neg2 b3)

theorem d19759 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 33 ∨ ¬ v 158 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : v 71 := u9x0 (d19751 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b42 : ¬ v 42 := u9x0 (d19756 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b73 : v 73 := u17x0 (d19758 v h) b122 (neg2 b43) b27 b193 b76 (neg2 b157) (neg2 b158) b178 b192 (neg2 b71) (neg2 b2) (neg2 b26) (neg2 b3) (neg2 b25) b101 b74
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b261 : ¬ v 261 := u9x0 (d18459 v h) b82 b42 b85 b161 b120 b160 b118 b18
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : v 46 := u10x1 (d19757 v h) (neg2 b73) b12 b122 b193 b229 (neg2 b71) b4 (neg2 b70) b18
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b38 : ¬ v 38 := u13x3 (d19733 v h) (neg2 b158) (neg2 b46) b42 (neg2 b22) b33 b34 (neg2 b26) b189 b4 b41 b74 b18
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b69 : v 69 := u5x1 h.g15.c1864 b34 b38 (neg2 b83) b72
  have b281 : v 281 := u12x1 (d18673 v h) b34 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b19 b101 b81
  have b6 : v 6 := u5x0 h.g11.c1141 (neg2 b69) b74 (neg2 b71) b76
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  have b9 : ¬ v 9 := u7x0 (d18672 v h) b194 b230 (neg2 b5) b122 (neg2 b6) (neg2 b43)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d19760 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 158 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b71 : v 71 := u9x0 (d19751 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b42 : ¬ v 42 := u9x0 (d19756 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b73 : v 73 := u17x0 (d19758 v h) b122 (neg2 b43) b27 b193 b76 (neg2 b157) (neg2 b158) b178 b192 (neg2 b71) (neg2 b2) (neg2 b26) (neg2 b3) (neg2 b25) b101 b74
  have b22 : ¬ v 22 := u11x0 (d19759 v h) b33 (neg2 b158) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  exact u5x5 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75) b72

theorem d19761 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u9x0 (d19756 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b71 : v 71 := u9x0 (d19751 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b33 : v 33 := u10x0 (d19760 v h) (neg2 b158) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b69 : v 69 := u8x6 (d18923 v h) b72 (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b6 : v 6 := u5x0 h.g11.c1141 (neg2 b69) b74 (neg2 b71) b76
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b122 : ¬ v 122 := u7x1 (d19113 v h) b118 (neg2 b33) b120 b121 (neg2 b3) b101
  have b261 : ¬ v 261 := u9x0 (d18459 v h) b82 b42 b85 b161 b120 b160 b118 b18
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b81 : ¬ v 81 := u5x1 h.g16.c1891 b34 b38 (neg2 b83) b72
  have b43 : v 43 := u12x6 (d18550 v h) b42 b34 (neg2 b75) (neg2 b73) (neg2 b26) b19 (neg2 b25) b101 b81 (neg2 b3) b18
  have b281 : v 281 := u12x1 (d18673 v h) b34 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b19 b101 b81
  have b9 : ¬ v 9 := u7x0 (d18672 v h) b194 b230 (neg2 b5) b122 (neg2 b6) (neg2 b43)
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d19762 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 158 ∨ v 42 ∨ ¬ v 71 ∨ ¬ v 2 ∨ v 82 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b161 : v 161 := u9x4 (d18459 v h) (neg2 b261) b82 b42 b85 b120 b160 b118 b18
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b6 : v 6 := u3x2 h.g26.c3509 (neg2 b161) (neg2 b71)
  exact u10x10 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b25) b33 b76 b189 (neg2 b3) b18

theorem d19763 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b71 : v 71 := u9x0 (d19751 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b42 : ¬ v 42 := u9x0 (d19756 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b158 : ¬ v 158 := u9x0 (d19761 v h) b34 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b33 : v 33 := u12x0 (d19762 v h) b158 b42 (neg2 b71) (neg2 b2) b82 (neg2 b26) b189 b4 b85 b74 b18
  have b76 : ¬ v 76 := u10x0 (d19755 v h) (neg2 b33) b158 b228 b192 b120 b34 b4 b74 b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b161 : v 161 := u9x4 (d18459 v h) (neg2 b261) b82 b42 b85 b120 b160 b118 b18
  have b6 : v 6 := u3x2 h.g26.c3509 (neg2 b161) (neg2 b71)
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d19764 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 194 ∨ v 122 ∨ ¬ v 2 ∨ v 12 ∨ ¬ v 156 ∨ ¬ v 42 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b46 : ¬ v 46 := u4x3 h.g7.c627 (neg2 b34) (neg2 b38) (neg2 b42)
  have b230 : v 230 := u5x4 h.g41.c5522 b12 b122 b46 b194
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b58 : v 58 := u7x1 (d19377 v h) (neg2 b156) (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  exact u4x4 h.g8.c683 (neg2 b34) (neg2 b38) (neg2 b58) (neg2 b62)

theorem d19765 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 194 ∨ v 122 ∨ v 43 ∨ ¬ v 2 ∨ ¬ v 156 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b58 : v 58 := u7x1 (d19377 v h) (neg2 b156) (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

end Cached8101.EightSquare
